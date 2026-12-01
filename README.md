# Elliptic Curves

This project formalizes some of the arithmetic of elliptic curves over number fields (and, more
generally, over fraction fields of Dedekind domains) in Lean 4. Its centerpieces are a complete
proof of the **Mordell-Weil Theorem** and the machinery of **explicit 2-descent**: the 2-Selmer
group, the formal group of an elliptic curve over a local field, and the local computations that
feed a rank bound. The development is `sorry`-free.

It grew out of the [Heights](https://github.com/MichaelStollBayreuth/Heights) project and was split
off from it once it became independent of the heights implementation there: the general theory of
height functions (admissible absolute values, the Northcott property, heights on projective space,
heights under polynomial maps) has meanwhile been upstreamed to Mathlib
(`Mathlib.NumberTheory.Height`), and this repository builds on it. The group `Units.ModPow` of
units modulo `n`-th powers, the first piece of this repository's general material to be
upstreamed, is in Mathlib as well (`Mathlib.GroupTheory.QuotientGroup.UnitsModPow`, PR #44614).

Everything under [`EllipticCurves/Mathlib/`](EllipticCurves/Mathlib) is general-purpose support
that has nothing intrinsically to do with the elliptic-curve application and is intended for
eventual upstreaming to Mathlib; the elliptic-curve-specific development lives directly under
[`EllipticCurves/`](EllipticCurves).

## The Mordell-Weil Theorem

The group `E(K)` of `K`-rational points of an elliptic curve `E` over a number field `K` is
finitely generated. The end result is `WeierstrassCurve.Affine.fg_point_of_numberField` in
[`MordellWeil.lean`](EllipticCurves/MordellWeil.lean), for arbitrary Weierstrass models. It is
deduced from the more general `fg_point`, which works for `E` given by a Weierstrass equation
`y² = x³ + a₂·x² + a₄·x + a₆` (so with `a₁ = a₃ = 0`) over the fraction field `K` of a Dedekind
domain `R` such that `K` has admissible absolute values satisfying the Northcott property and such
that for each irreducible factor `p` of the cubic, the integral closure of `R` in `K[X]/(p)` has
finite class group and finitely generated unit group. (These per-factor hypotheses cannot be
replaced by the corresponding hypotheses on `R` itself; see the docstring of `fg_point`.) The
reduction to this normal form (`fg_point_of_variableChange`) completes the square via an admissible
change of variables, which is possible whenever `2` is invertible in `K`, and uses the induced
computable isomorphism of point groups `(C • W).Point ≃+ W.Point` from
[`VariableChange.lean`](EllipticCurves/VariableChange.lean) (shared with the FLT project).

The proof follows the classical route:

* The **descent** step is Mathlib's `AddCommGroup.fg_of_descent'` (an abelian group carrying a
  suitable height function with `G/2G` finite is finitely generated), originally developed in the
  Heights project and since upstreamed.
* The **height function**: [`MordellWeil.lean`](EllipticCurves/MordellWeil.lean) shows that the
  naïve height `h(P) = logHeight (x(P))` on `E(K)` satisfies the *approximate parallelogram law*
  `|h(P+Q) + h(P−Q) − 2·h(P) − 2·h(Q)| ≤ C` (`approx_parallelogram_law`), using Mathlib's bounds
  on heights of images under tuples of homogeneous polynomials, and that sets of points of bounded
  height are finite when `K` has the Northcott property (`finite_naiveHeight_le`). This also yields
  the finiteness of the torsion subgroup of `E(K)` (`finite_torsion`).
* The **Weak Mordell-Weil Theorem** (below) supplies the finiteness of `E(K)/2E(K)`.

## Explicit 2-descent and the 2-Selmer group

* The **Weak Mordell-Weil Theorem**: `E(K)/2E(K)` is finite. This is
  `finiteIndex_range_nsmulAddMonoidHom_two` in
  [`WeakMordellWeil.lean`](EllipticCurves/WeakMordellWeil.lean), proved over fraction fields of
  Dedekind domains (with the finiteness hypotheses above) via the `x − T` descent map of
  [`DescentMap.lean`](EllipticCurves/DescentMap.lean): `E(K)/2E(K)` embeds into the group
  `Aˣ/(Aˣ)²` of square classes of the étale algebra `A = K[X]/(f)` for the cubic `f` with
  `y² = f(x)`, with image contained in the 2-Selmer group `A(S, 2)` for any finite
  set `S` outside which the coefficients of `f` are integral and its discriminant is a unit
  (`range_μ_le_selmerGroupA`), and the latter group is finite
  (`IsDedekindDomain.finite_selmerGroup`). The image also lies in the kernel of the norm map, which
  is not needed for finiteness but cuts the group down in explicit computations
  (`AdjoinRoot.norm_mk_eq_resultant`).

* The **2-Selmer group** of an elliptic curve is set up in
  [`SelmerGroup.lean`](EllipticCurves/SelmerGroup.lean), over a number field continued in
  [`SelmerGroupNumberField.lean`](EllipticCurves/SelmerGroupNumberField.lean): the local conditions
  `W.localCondition L ≤ Units.ModPow W.A 2` at the completions of `K`, the Selmer group
  `W.selmerGroup₂` as a subgroup of the square classes of the étale algebra cut out by them, and:
  * `range_μ_le_selmerGroup₂` together with `ker μ = 2E(K)` bounds `E(K)/2E(K)` by the Selmer group;
  * `card_range_μ` gives `#(im μ) = 2^(rank E(K)) · #E(K)[2]`, whence the rank bound
    `pow_rank_le_card_of_range_μ_le`;
  * `selmerGroup₂_le_selmerGroupA_inf_ker` and `selmerGroup₂_eq_badPrimes₂` (over a number
    field) reduce membership to the *finitely many* local conditions at the bad and infinite
    places, inside the finite group `A(S,2) ⊓ ker N`, so the Selmer group is finite
    (`finite_selmerGroup₂`). Here `S = discBadPrimes` is sharper than the naïve set of bad
    primes: it contains only the places where `disc f` vanishes to order at least `2` or a
    coefficient of `f` has a pole. This rests on two refinements of the local analysis: at a
    finite place with integral coefficients where `disc f` vanishes to order at most `1`, the
    local descent image consists of unramified classes — in *any* residue characteristic, so
    with no condition at `2` (`range_μ_le_selmerGroupA_empty_of_exp_neg_one_le_discr`) — and
    when moreover the residue characteristic is odd, it is *exactly* the group of unramified
    classes with trivial norm (`selmerGroupA_inf_ker_normM_eq_range_μ`, proved by counting
    both sides), so such places are effectively good and their local conditions disappear
    from the description (only the even places of `badPrimes₂` retain a condition beyond
    unramifiedness, because of the extra factor `(#𝔽_v)^(v(2))` in the local counting
    formula);
  * the local image sizes `#E(K_v)[2] · ‖2‖_v⁻¹` are computed at every place
    (`card_range_μ_adicCompletion`, `card_range_μ_completion_isReal`,
    `card_range_μ_completion_isComplex`) — the real case by the sign analysis over `ℝ` of
    [`Mathlib/RealEtale.lean`](EllipticCurves/Mathlib/RealEtale.lean).

  The whole reduction is fully proved; it rests on the formal-group results described next.

The goal towards which this machinery is aimed is a formal proof that the Mordell-Weil group of
`y² = x³ − x + 1` over `ℚ` is isomorphic to `ℤ`, as a show-piece for formalized explicit 2-descent.
For this curve the discriminant of the cubic is `−23`, which is squarefree, so `discBadPrimes` is
*empty* and the 2-Selmer group is contained in the kernel of the norm on the unramified square
classes (`A(∅,2) ⊓ ker N`) of the cubic field of discriminant `−23` — a group of order `2`, since
that field has class number `1` and unit rank `1`. This computation is carried out in
[`RankExample.lean`](EllipticCurves/RankExample.lean): `#Sel₂(E/ℚ) ≤ 2`
(`card_selmerGroup₂_le_two`), hence, using the torsion-freeness of `E(ℚ)`, `rank E(ℚ) ≤ 1`
(`finrank_point_le_one`), and hence — `E(ℚ)` being finitely generated, torsion-free, and
containing the point `(1, 1)` — the **show-piece result `E(ℚ) ≅ ℤ`**
(`nonempty_point_addEquiv_int`, via the generic
`AddCommGroup.nonempty_addEquiv_int_of_finrank_le_one`). Both number-theoretic inputs on the
cubic field are fully proved from the single key fact that its field discriminant times a
square is `−23` (`NumberField.exists_eq_discr_mul_sq` via
`AdjoinRoot.discr_powerBasis_eq_discr`): the divisibility makes the Minkowski bound less
than `2`, giving the trivial class group
(`NumberField.RingOfIntegers.isPrincipalIdealRing_of_finrank_eq_three_of_abs_discr_le`), and
the negative sign forces signature `(1, 1)`, giving unit rank `1` by Dirichlet's unit theorem
(`NumberField.Units.finrank_eq_one_of_finrank_eq_three_of_discr_neg`). The whole chain is thus
`sorry`-free.
The reduction to these inputs runs
via general building blocks: `x³ − x + 1` is irreducible (by reduction
mod `2`) with squarefree discriminant, `discBadPrimes (𝓞 ℚ) = ∅`
(`discBadPrimes_eq_empty_of_squarefree` +
`notMem_pow_two_of_squarefree`), a trivial class group makes each factor's everywhere-unramified
Selmer group a quotient of the unit square classes
(`IsDedekindDomain.card_selmerGroup_empty_le`), whose order is `2^(rank+1)`
(`Units.card_modPow_two`), and the norm condition halves the bound because the class of `−1` is
everywhere unramified with nonsquare norm (`two_mul_card_selmerGroup₂_le`).

## Formal groups over local fields

The local input to the 2-descent — the structure of `E(K_v)` and the size of the group of
everywhere-unramified square classes — comes from the theory of formal groups, developed here in
full (in the Heights project these statements were `sorry`ed).

* [`WeierstrassFormalGroup/`](EllipticCurves/WeierstrassFormalGroup) (seven files)
  builds the formal group of a Weierstrass curve and its consequences: the fixed-point series
  `w(t)` and the chord data ([`Chord.lean`](EllipticCurves/WeierstrassFormalGroup/Chord.lean),
  [`ThirdPoint.lean`](EllipticCurves/WeierstrassFormalGroup/ThirdPoint.lean)), the formal
  group law `WeierstrassCurve.formalGroupLaw`
  ([`GroupLaw.lean`](EllipticCurves/WeierstrassFormalGroup/GroupLaw.lean)), the valuation
  estimates for an integral model
  ([`Foundations.lean`](EllipticCurves/WeierstrassFormalGroup/Foundations.lean),
  [`Eval.lean`](EllipticCurves/WeierstrassFormalGroup/Eval.lean)), the formal point, the
  filtration `E_{n+1}(K_v)` and the structure theorem — `E(K_v)` has a finite-index subgroup
  isomorphic to `(𝒪_v, +)`, on an integral model from Mathlib's
  `WeierstrassCurve.exists_isIntegral`, and `E₁(K_v)` is torsion-free under the standard
  ramification condition
  ([`Filtration.lean`](EllipticCurves/WeierstrassFormalGroup/Filtration.lean)) — and the
  point-level reduction homomorphism `redHom : E(K_v) → Ẽ(k_v)`, injective on torsion and
  order-preserving there
  ([`Reduction.lean`](EllipticCurves/WeierstrassFormalGroup/Reduction.lean)).
* [`Mathlib/AdicFormalGroupLog.lean`](EllipticCurves/Mathlib/AdicFormalGroupLog.lean): the
  formal logarithm over `𝒪_v` scaled by a multiple `c` of the residue characteristic, which has
  integral coefficients and an integral compositional inverse; for `c = π^e` it identifies the
  filtration step `E_{e+1}(K_v)` with `(𝔪, +)`, compatibly with the filtrations.
* [`Mathlib/Chabauty/`](EllipticCurves/Mathlib/Chabauty): a general multivariate formal-group-law
  kit — `ChabautyColeman.FormalGroupLaw` and its `𝔪`-points, the formal logarithm with the bound
  for the `p`-power denominators of its coefficients, and the scaled formal group law, over the
  multivariate power-series evaluation layer of `MvPSeries.lean`. The author's formalization of
  the Chabauty–Coleman bound for hyperelliptic curves
  ([HyperellipticCurves](https://github.com/MichaelStollBayreuth/HyperellipticCurves)) takes the
  kit from here.
* [`Mathlib/FormalGroup.lean`](EllipticCurves/Mathlib/FormalGroup.lean): the multiplicative (`𝔾ₘ`)
  analogue of that structure theorem, `card_selmerGroup_integralClosure` — for odd residue
  characteristic, the group of everywhere-unramified square classes of a finite separable extension
  of `K_v` has order `2` (proved via Henselianity of `𝒪_v`, using
  [`Mathlib/Henselian.lean`](EllipticCurves/Mathlib/Henselian.lean)); also the valuation of the
  norm from such an extension, `v(N(z)) = w(z)^f` with `f` the inertia degree
  (`valued_norm_eq_pow_inertiaDeg`), which powers the norm-parity argument behind the
  effectively-good-place sharpening above.

## Certificates from reduction: infinite order and torsion-freeness

[`InfiniteOrder.lean`](EllipticCurves/InfiniteOrder.lean) turns the reduction map into two
certificates:

* **infinite order**: since base change `E(K) → E(K_v)` is injective (`pointMap_injective`) and
  reduction is injective on torsion, a nonzero point whose reductions at two good primes are
  torsion of *coprime* orders cannot itself be torsion (`not_isOfFinAddOrder_of_coprime_red`);
* **torsion-freeness of `E(K)`**: the order of a torsion point equals the order of its reduction
  at any good prime satisfying the ramification condition, so it divides the number of points of
  that reduction (`addOrderOf_dvd_natCard_red` in
  [`ReductionAtPrime.lean`](EllipticCurves/ReductionAtPrime.lean)); if the point counts of
  finitely many such reductions have gcd `1`, then `E(K)` is torsion-free
  (`isAddTorsionFree_of_gcd_natCard_red_eq_one`, with a two-prime version
  `isAddTorsionFree_of_coprime_natCard_red`).

[`InfiniteOrderExample.lean`](EllipticCurves/InfiniteOrderExample.lean) instantiates both for
`y² = x³ − x + 1` over `ℚ`: the point `P = (1, 1)` has infinite order
(`not_isOfFinAddOrder_P`; modulo `3` the reduced point is killed by `7`, modulo `5` by `8`, and
`gcd(7, 8) = 1`), and `E(ℚ)` is torsion-free (an `IsAddTorsionFree` instance; the reduction
counts `#E(𝔽₃) = 7` and `#E(𝔽₅) = 8` are coprime). The torsion facts `7 • P̃ = 0` and
`8 • P̃ = 0` are closed by `decide +kernel` — Mathlib's point addition is noncomputable, so plain
`decide` gets stuck, but the operations reduce in the kernel — while the point counts are plain
`decide`s using the `Fintype` instance on point groups from
[`Mathlib/EllipticCurvePoint.lean`](EllipticCurves/Mathlib/EllipticCurvePoint.lean), which
enumerates `ZMod p × ZMod p` and decides the curve equation pointwise. By the Mordell-Weil
theorem, `E(ℚ)` is therefore free abelian of positive rank; the 2-descent rank bound `≤ 1` of
[`RankExample.lean`](EllipticCurves/RankExample.lean) then gives `E(ℚ) ≅ ℤ` (see above).

## Supporting theory intended for Mathlib

Beyond the formal-group files above, [`EllipticCurves/Mathlib/`](EllipticCurves/Mathlib) contains:

* [`FractionalIdeal.lean`](EllipticCurves/Mathlib/FractionalIdeal.lean): the group of invertible
  fractional ideals of a Dedekind domain is free abelian on the height one primes
  (`FractionalIdeal.factorization`); `n`-th roots of `n`-divisible fractional ideals
  (`exists_pow_eq`).
* [`SIntegers.lean`](EllipticCurves/Mathlib/SIntegers.lean): the ring `𝒪_S` of `S`-integers of `K`
  is a Dedekind domain with fraction field `K`; its height one primes are exactly the `v ∉ S`; and
  its class group is `Cl(R)` modulo the classes of the primes in `S`. (`𝒪_S` is in general *not* a
  localization of `R`; see the file for a warning.)
* [`SelmerGroup.lean`](EllipticCurves/Mathlib/SelmerGroup.lean): the fundamental exact sequence
  `1 → 𝒪_S^× / (𝒪_S^×)ⁿ → K(S, n) → Cl_S(R)[n] → 1` for the Selmer group `K(S, n)`, whence `K(S, n)`
  is finite when `S` is finite, `Cl(R)` is finite and `R^×` is finitely generated
  (`finite_selmerGroup`; a `TODO` in Mathlib). On the way, Dirichlet's `S`-unit theorem (`𝒪_S^×`
  finitely generated, of rank `rank R^× + #S`).
* [`Basic.lean`](EllipticCurves/Mathlib/Basic.lean): general-purpose ingredients on groups,
  valuations and Dedekind domains, e.g. the finiteness of the primes of an extension lying above
  a finite set of primes (`IsDedekindDomain.HeightOneSpectrum.finite_preimage_under`).
* [`Polynomial.lean`](EllipticCurves/Mathlib/Polynomial.lean): the decomposition of an étale
  algebra `K[X]/(f)` (for `f` squarefree) into a product of field factors, norms on `AdjoinRoot`
  via resultants (`AdjoinRoot.norm_mk_eq_resultant`) and as products over the field factors
  (`AdjoinRoot.norm_eq_prod_norm_projFactor`, via a dependent-family version of
  `Algebra.norm_pi`), and the discriminant of a polynomial with a split-off root
  (`Polynomial.discr_X_sub_C_mul`).
* [`NumberField.lean`](EllipticCurves/Mathlib/NumberField.lean): class group and unit group of
  the integral closure of `𝓞 K` in a finite extension, and the class number and unit rank of a
  cubic field from its discriminant.
* [`EllipticCurvePoint.lean`](EllipticCurves/Mathlib/EllipticCurvePoint.lean): decidability of
  the (non)singular-point predicates of a Weierstrass curve, `Finite`/`Fintype` instances for the
  point group over a finite ring (making point counts over `ZMod p` computable by `decide`), and
  the point-group isomorphism induced by an isomorphism of base fields (`Point.mapEquiv`); also
  affine Weierstrass formulae (`evalEval_polynomialY_eq_sub_negY`,
  `nonsingular_iff_of_Y_eq_negY`, `Y_sub_negY_mul_Y_sub`) and the valuation of `addX` at a
  non-integral slope (`valuation_addX_of_one_lt`).
* [`AdicCompletionExtension.lean`](EllipticCurves/Mathlib/AdicCompletionExtension.lean): the
  extension `K_v →+* L_w` of adic completions along an extension of Dedekind domains with `w ∣ v`,
  its compatibility with the valuations (up to ramification) and rings of integers (adapted from the
  FLT project), and the Henselianity of the complete DVR `𝒪_v`.
* [`Finsupp.lean`](EllipticCurves/Mathlib/Finsupp.lean): small additions to the `Finsupp` API for
  multi-indices and their degree.
* [`Topology.lean`](EllipticCurves/Mathlib/Topology.lean): a uniform group whose neighbourhoods of
  `1` contain subgroups of finite index is totally bounded, and on a compact set locally working
  witnesses can be chosen from a finite set.
* [`RealEtale.lean`](EllipticCurves/Mathlib/RealEtale.lean): the sign decomposition of `ℝ[X]/f` and
  the square classes of its units as sign patterns at the real roots (used at the real places, and
  intended to generalize to hyperelliptic descent maps).
* [`Henselian.lean`](EllipticCurves/Mathlib/Henselian.lean): finite algebras over a Henselian local
  ring are products of local rings, and finite local ones are again Henselian (vendored from the FLT
  project).

## Layout

The Lean source lives under [`EllipticCurves/`](EllipticCurves); the root module
[`EllipticCurves.lean`](EllipticCurves.lean) imports every module in the project (regenerate with
`lake exe mk_all`). The project is built against a pinned version of Mathlib (see
[`lakefile.toml`](lakefile.toml) and [`lean-toolchain`](lean-toolchain)); run
`lake exe cache get` before `lake build`.

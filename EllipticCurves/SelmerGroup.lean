/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

public import EllipticCurves.Mathlib.RealEtale
public import EllipticCurves.WeakMordellWeil
public import Mathlib

/-!
# The 2-Selmer group of an elliptic curve

Let `E : y² = x³ + a₂x² + a₄x + a₆` be an elliptic curve over a field `K` (with `a₁ = a₃ = 0`),
let `A = K[X]/(f)` be its étale algebra and `μ : E(K) → Aˣ/(Aˣ)²` the `x - T` descent map of
`EllipticCurves.DescentMap`. For a field extension `L/K` (think: a completion of
`K`), everything base-changes, and we obtain a *local condition*
`W.localCondition L ≤ Units.ModPow W.A 2`: the classes whose image in `Aₗˣ/(Aₗˣ)²` lies in the
image of the local descent map `μ_L`.

The **2-Selmer group** of `E` is the subgroup of `ker (norm : Aˣ/(Aˣ)² → Kˣ/(Kˣ)²)` cut out by
the local conditions at all completions of `K`. Here we define it relative to a Dedekind domain
`R` with fraction field `K` (giving the completions at the finite places) together with an
auxiliary family `Loc` of `K`-fields (giving the completions at the archimedean places in the
number field case): see `WeierstrassCurve.Affine.selmerGroup₂`. For a number field `F` the
2-Selmer group of `E/F` is `W.selmerGroup₂ (𝓞 F) (fun v : InfinitePlace F ↦ v.Completion)`;
`EllipticCurves.SelmerGroupNumberField` cuts it out of a finite group by finitely many local
conditions.

## Main statements

* `range_μ_le_selmerGroup₂`: the image of `μ` is contained in the 2-Selmer group; since
  `ker μ = 2E(K)`, this bounds `E(K)/2E(K)` by the Selmer group.
* `card_range_μ`: `#(im μ) = 2 ^ rank E(K) · #E(K)[2]` for finitely generated `E(K)`, so
  together with the previous item the 2-Selmer group bounds the rank
  (`pow_rank_le_card_of_range_μ_le`).
* `card_range_μ_completion_isReal`, `card_range_μ_completion_isComplex`: the size of the local
  image is `#E(K_v)[2] / 2` at a real place and `1` at a complex place, that is,
  `#E(K_v)[2] · ‖2‖_v⁻¹` as at the finite places
  (`WeierstrassCurve.Affine.card_range_μ_adicCompletion`). These formulas certify that a
  computed local image is the full one. The real case is a sign analysis over `ℝ`, transported
  along `v.Completion ≃+* ℝ`.

## Towards explicit computations

The show-piece, in `EllipticCurves.RankExample`, is a formal proof that the Mordell-Weil group
of `y² = x³ - x + 1` over `ℚ` is isomorphic to `ℤ`: here `f = x³ - x + 1` is irreducible with
discriminant `-23`, so `A` is the cubic field of discriminant `-23`, whose class group is
trivial and whose unit group has rank `1`; the 2-Selmer group turns out to have
`𝔽₂`-dimension `1`, which together with the point `(1, 1)` of infinite order and
`E(ℚ)[2] = 0` pins down `E(ℚ) ≅ ℤ`. The definitions below are therefore kept close to the
objects one actually computes with (`S`-Selmer groups of étale algebras, local images at
finitely many places).
-/

@[expose] public section

open Polynomial IsDedekindDomain

namespace WeierstrassCurve.Affine

variable {K : Type*} [Field K] (W : Affine K)

/-!
### The `x - T` map beyond the weak Mordell-Weil theorem

The following material about the descent map `μ` of `EllipticCurves.DescentMap` is not
needed for the finiteness of `E(K)/2E(K)` (`EllipticCurves.WeakMordellWeil`): the norm
computations (Step 5 there), the `2`-torsion of `E(K)`, the refined sets of bad primes and the
cardinality bound for `A(S,2)`. It feeds the Selmer-group computations of this file and of
`EllipticCurves.SelmerGroupNumberField`.
-/

section Norm

/-- The norm of `x - θ` is `f x`. -/
lemma norm_mk_C_sub_X (x : K) : Algebra.norm K (AdjoinRoot.mk W.f (C x - X)) = W.f.eval x := by
  have hd : (C x - X).natDegree = 1 := by compute_degree!
  rw [AdjoinRoot.norm_mk_eq_resultant W.monic_f, hd, resultant_C_sub_X _ _ _ le_rfl]

/-- If `x` is a root of `f`, then the norm of `x - θ + fCofactor x`, which is the element
representing `f' θ` in this case, is the square `(f' x)²`. -/
lemma norm_mk_C_sub_X_add_fCofactor {x : K} (hx : W.f.eval x = 0) :
    Algebra.norm K (AdjoinRoot.mk W.f (C x - X + W.fCofactor x))
      = (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) ^ 2 := by
  have hq : (W.fCofactor x).natDegree = 2 := W.natDegree_fCofactor x
  have hqx : (W.fCofactor x).eval x = 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ :=
    W.eval_fCofactor_self x
  have hp : (C x - X + W.fCofactor x).natDegree = 2 := by
    simp only [fCofactor]
    compute_degree!
  have hpx : (C x - X + W.fCofactor x).eval x = 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ := by
    rw [eval_add, ← hqx]
    simp
  rw [AdjoinRoot.norm_mk_eq_resultant W.monic_f, hp, W.natDegree_f]
  conv_lhs => rw [W.f_eq_mul_of_eval_eq_zero hx]
  rw [show (3 : ℕ) = (W.fCofactor x).natDegree + (X - C x).natDegree by
        rw [hq, natDegree_X_sub_C],
    resultant_mul_left _ _ _ 2 hp.le, hq, natDegree_X_sub_C]
  -- the factor coming from `X - C x` is `p.eval x`
  rw [show (X - C x) = (X - C x) ^ 1 by rw [pow_one],
    resultant_X_sub_C_pow_left _ _ _ _ hp.le, pow_one, hpx]
  -- the factor coming from `fCofactor x` is `(C x - X).resultant`, since `fCofactor x ≡ 0`
  have hres : (W.fCofactor x).resultant (C x - X) 2 2 = 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ := by
    have h := resultant_add_right_deg (W.fCofactor x) (C x - X) 2 1 1 (by compute_degree!)
    simp only [show (1 : ℕ) + 1 = 2 from rfl, pow_one] at h
    rw [h, show (W.fCofactor x).coeff 2 = 1 by
        rw [← hq]; exact (W.monic_fCofactor x).coeff_natDegree,
      one_mul, resultant_C_sub_X _ _ _ hq.le, hqx]
  rw [show C x - X + W.fCofactor x = (C x - X) + W.fCofactor x * 1 by ring,
    resultant_add_mul_right (W.fCofactor x) (C x - X) 1 2 2 (by simp) hq.le, hres]
  ring

/-- The class of `f'` in `K[X]/⟨g⟩`, for any modulus `g` (e.g. `f` itself or one of its
irreducible factors), is `3 θ² + 2 a₂ θ + a₄`, where `θ` is the image of `X`. -/
lemma mk_derivative_f (g : K[X]) : AdjoinRoot.mk g (derivative W.f) =
    3 * AdjoinRoot.root g ^ 2 + 2 * algebraMap K (AdjoinRoot g) W.a₂ * AdjoinRoot.root g
      + algebraMap K (AdjoinRoot g) W.a₄ := by
  rw [derivative_f]
  simp [AdjoinRoot.mk_C, map_ofNat, ← AdjoinRoot.algebraMap_eq]

/-- The norm of `f' θ` is `-disc f` (this needs `3 ≠ 0` in `K`, so that `f'` is honestly
quadratic). -/
lemma norm_mk_derivative_f (h3 : (3 : K) ≠ 0) :
    Algebra.norm K (AdjoinRoot.mk W.f (derivative W.f)) = -W.f.discr := by
  have h := Polynomial.resultant_deriv (f := W.f)
    (by rw [← natDegree_pos_iff_degree_pos, natDegree_f]; norm_num)
  rw [natDegree_f, W.monic_f.leadingCoeff, mul_one] at h
  norm_num at h
  rw [AdjoinRoot.norm_mk_eq_resultant W.monic_f, W.natDegree_derivative_f h3, natDegree_f, h]

end Norm

section TwoTorsion

variable {W} [DecidableEq K] [W.IsCharNeTwoNF] [W.IsElliptic]

/-!
### The `2`-torsion of the group of points

In our situation (`a₁ = a₃ = 0`, so `-(x, y) = (x, -y)`), the `2`-torsion consists of the
origin together with the points `(x, 0)` at the roots of `f`; in particular its order is
the number of roots of `f` in `K` plus one.
-/

lemma two_nsmul_some_eq_zero {x : K} (hx : W.f.eval x = 0) :
    (2 : ℕ) • (Point.some _ _ (W.nonsingular_of_eval_f_eq_zero hx) : W.Point) = 0 := by
  rw [two_nsmul, add_eq_zero_iff_eq_neg, Point.neg_some, Point.some.injEq]
  refine ⟨rfl, ?_⟩
  rw [negY_of_isCharNeTwoNF, neg_zero]

lemma y_eq_zero_of_two_nsmul_eq_zero {x y : K} (h : W.Nonsingular x y)
    (h2 : (2 : ℕ) • (Point.some _ _ h : W.Point) = 0) :
    y = 0 := by
  have h20 : (2 : K) ≠ 0 := W.two_ne_zero
  rw [two_nsmul, add_eq_zero_iff_eq_neg, Point.neg_some, Point.some.injEq] at h2
  have hy : 2 * y = 0 := by linear_combination h2.2.trans (negY_of_isCharNeTwoNF ..)
  rcases mul_eq_zero.mp hy with h' | h'
  · exact absurd h' h20
  · exact h'

/-- The `2`-torsion of the group of points consists of the origin and the points `(x, 0)`
at the roots of `f`. -/
theorem card_ker_nsmul_two :
    Nat.card (nsmulAddMonoidHom (α := W.Point) 2).ker =
      Nat.card {x : K // W.f.eval x = 0} + 1 := by
  have hfin : Finite {x : K | W.f.eval x = 0} :=
    Set.Finite.to_subtype (Polynomial.finite_setOfPred_isRoot W.f_ne_zero)
  set pt : {x : K | W.f.eval x = 0} → W.Point :=
    fun x ↦ Point.some _ _ (W.nonsingular_of_eval_f_eq_zero x.prop)
  have hinj : Function.Injective pt := by
    intro a b hab
    exact Subtype.ext ((Point.some.injEq _ _ _ _ _ _).mp hab).1
  -- the kernel is the origin together with the image of the roots
  have hset : ((nsmulAddMonoidHom (α := W.Point) 2).ker : Set W.Point) =
      insert 0 (Set.range pt) := by
    ext P
    constructor
    · intro hP
      induction P with
      | zero => exact Set.mem_insert _ _
      | some x y h =>
        have hy := W.y_eq_zero_of_two_nsmul_eq_zero h hP
        subst hy
        have hx : W.f.eval x = 0 := by
          have := (W.equation_iff_eval_f_eq_sq x 0).mp h.1
          simpa using this
        exact Set.mem_insert_of_mem _ ⟨⟨x, hx⟩, rfl⟩
    · intro hP
      rcases Set.mem_insert_iff.mp hP with rfl | ⟨x, rfl⟩
      · exact zero_mem _
      · exact W.two_nsmul_some_eq_zero x.prop
  calc Nat.card (nsmulAddMonoidHom (α := W.Point) 2).ker
      = ((nsmulAddMonoidHom (α := W.Point) 2).ker : Set W.Point).ncard :=
        Nat.card_coe_set_eq _
    _ = (insert 0 (Set.range pt)).ncard := by rw [hset]
    _ = (Set.range pt).ncard + 1 :=
        Set.ncard_insert_of_notMem (by intro ⟨x, hx⟩; exact Point.some_ne_zero _ hx)
    _ = Nat.card {x : K // W.f.eval x = 0} + 1 := by
        rw [← Nat.card_coe_set_eq, Nat.card_range_of_injective hinj]
        rfl

/-!
### Step 5: show that `im μ` is contained in the kernel of the norm map.

The norm `Algebra.norm K : W.A →* K` sends units to units, hence induces a homomorphism
`normM : W.M →* Units.ModPow K 2` on square classes. We must show `normM ∘ μ = 1`.

Writing `f = (X - θ₁) * (X - θ₂) * (X - θ₃)` over a splitting field, the two cases are:

* if `f x ≠ 0`, then `N (x - θ) = ∏ᵢ (x - θᵢ) = f x = y²`, a square;
* if `f x = 0`, then `N (f' θ) = (f' x)²`, again a square.

Both are instances of `AdjoinRoot.norm_mk_eq_resultant`: the norm of `AdjoinRoot.mk g p` for monic
`g` is the resultant of `g` and `p`. `WeierstrassCurve.Affine.norm_mk_C_sub_X` and
`WeierstrassCurve.Affine.norm_mk_C_sub_X_add_fCofactor` (Step 1) deduce them from it by resultant
algebra; in the second case the factorization `f = fCofactor x * (X - C x)` splits the resultant
into two factors, each equal to `(W.fCofactor x).eval x = f' x`.

`AdjoinRoot.norm_mk_eq_resultant` is proved in `EllipticCurves.Mathlib.Basic`; it is a general fact
about `AdjoinRoot g` for monic `g` and looks worth upstreaming.
-/

section Step5

/-- The norm map on square classes, induced by `Algebra.norm K : W.A →* K`. -/
noncomputable def normM : W.M →* Units.ModPow K 2 :=
  Units.ModPow.map (Algebra.norm K) 2

/-- The image of `μX` lies in the kernel of the norm map on square classes. -/
lemma normM_μX_eq_one {x y : K} (h : W.Equation x y) : W.normM (W.μX x) = 1 := by
  rcases eq_or_ne (W.f.eval x) 0 with hx | hx
  · rw [μX_of_eval_f_eq_zero hx, normM, Units.ModPow.map_unit,
      Units.ModPow.mk_eq_one_iff_exists_val_eq_pow, IsUnit.unit_spec]
    exact ⟨3 * x ^ 2 + 2 * W.a₂ * x + W.a₄, W.norm_mk_C_sub_X_add_fCofactor hx⟩
  · rw [μX_of_eval_f_ne_zero hx, normM, Units.ModPow.map_unit,
      Units.ModPow.mk_eq_one_iff_exists_val_eq_pow, IsUnit.unit_spec]
    exact ⟨y, by rw [W.norm_mk_C_sub_X, (equation_iff_eval_f_eq_sq W x y).mp h]⟩

@[simp]
lemma normM_μ₀_eq_one (P : W.Point) : W.normM (W.μ₀ P) = 1 := by
  match P with
  | 0 => simp
  | .some x y h => exact normM_μX_eq_one h.1

/-- The image of `μ` is contained in the kernel of the norm map on square classes. -/
lemma range_μ_le_ker_normM : (μ (W := W)).range ≤ (normM (W := W)).ker := by
  rintro _ ⟨P, rfl⟩
  obtain ⟨P, rfl⟩ := Multiplicative.ofAdd.surjective P
  rw [MonoidHom.mem_ker, μ_apply]
  exact normM_μ₀_eq_one P

end Step5

end TwoTorsion

section BadPrimes

open WithZero in
/-- The places where the reduced cubic degenerates: `disc f` vanishes to order at least `2`,
or a coefficient has a pole. Away from these the local descent image consists of unramified
classes (in any residue characteristic). -/
def discBadPrimes (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K]
    [IsFractionRing R K] : Set (HeightOneSpectrum R) :=
  {v | ¬ exp (-1 : ℤ) ≤ v.valuation K W.f.discr} ∪ HeightOneSpectrum.Support R W.a₂ ∪
    HeightOneSpectrum.Support R W.a₄ ∪ HeightOneSpectrum.Support R W.a₆

/-- The places where the local condition genuinely constrains the 2-Selmer group: the
degenerate places of `WeierstrassCurve.Affine.discBadPrimes` together with all even places. -/
def badPrimes₂ (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K]
    [IsFractionRing R K] : Set (HeightOneSpectrum R) :=
  W.discBadPrimes R ∪ {v | v.valuation K 2 ≠ 1}

open WithZero in
/-- There are only finitely many places in `WeierstrassCurve.Affine.discBadPrimes`: where
`exp (-1) ≤ v(disc f)` fails, in particular `v(disc f) ≠ 1`, and `disc f` is nonzero. -/
lemma finite_discBadPrimes (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K]
    [IsFractionRing R K] [W.IsElliptic] [W.IsCharNeTwoNF] : (W.discBadPrimes R).Finite :=
  have h : {v : HeightOneSpectrum R | ¬ exp (-1 : ℤ) ≤ v.valuation K W.f.discr} ⊆
      {v | v.valuation K W.f.discr ≠ 1} := fun v hv he ↦
    hv ((le_of_le_of_eq (exp_le_exp.mpr (by lia)) exp_zero).trans he.ge)
  ((((HeightOneSpectrum.finite_setOf_valuation_ne_one W.discr_f_ne_zero).subset h).union
    (HeightOneSpectrum.Support.finite R W.a₂)).union
      (HeightOneSpectrum.Support.finite R W.a₄)).union
        (HeightOneSpectrum.Support.finite R W.a₆)

/-- There are only finitely many places in `WeierstrassCurve.Affine.badPrimes₂`. -/
lemma finite_badPrimes₂ (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K]
    [IsFractionRing R K] [W.IsElliptic] [W.IsCharNeTwoNF] : (W.badPrimes₂ R).Finite :=
  (W.finite_discBadPrimes R).union <|
    HeightOneSpectrum.finite_setOf_valuation_ne_one <| W.two_ne_zero

/-- The norm of the class of `-1` in the étale algebra is the class of `-1`: the algebra has
odd rank `3` over `K`. -/
lemma normM_neg_one : W.normM (QuotientGroup.mk (-1 : W.Aˣ)) = QuotientGroup.mk (-1 : Kˣ) := by
  have hnorm : Algebra.norm K (-1 : W.A) = -1 := by
    rw [show (-1 : W.A) = algebraMap K W.A (-1) by simp, Algebra.norm_algebraMap, W.finrank_A]
    norm_num
  rw [normM, Units.ModPow.map_mk]
  congr 1
  ext
  rw [Units.coe_map]
  simpa using hnorm

/-- If `-1` is not a square in `K`, the class of `-1` in the étale algebra has nontrivial
norm class. -/
lemma normM_neg_one_ne_one (h : ¬ IsSquare (-1 : K)) :
    W.normM (QuotientGroup.mk (-1 : W.Aˣ)) ≠ 1 := by
  rw [W.normM_neg_one, Ne, Units.ModPow.mk_eq_one_iff_isSquare]
  simpa using h

open WithZero in
/-- `WeierstrassCurve.Affine.discBadPrimes` is empty when the coefficients of the cubic are
everywhere integral and its discriminant vanishes at most to first order everywhere — e.g. for a
global integral model with squarefree `disc f`
(`IsDedekindDomain.HeightOneSpectrum.notMem_pow_two_of_squarefree`). -/
lemma discBadPrimes_eq_empty (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K]
    [IsFractionRing R K] (ha₂ : ∀ v : HeightOneSpectrum R, v.valuation K W.a₂ ≤ 1)
    (ha₄ : ∀ v : HeightOneSpectrum R, v.valuation K W.a₄ ≤ 1)
    (ha₆ : ∀ v : HeightOneSpectrum R, v.valuation K W.a₆ ≤ 1)
    (hd : ∀ v : HeightOneSpectrum R, exp (-1 : ℤ) ≤ v.valuation K W.f.discr) :
    W.discBadPrimes R = ∅ := by
  rw [discBadPrimes, Set.eq_empty_iff_forall_notMem]
  rintro v (((hv | hv) | hv) | hv) <;>
    simp only [Set.mem_ofPred_eq, HeightOneSpectrum.Support, Set.mem_ofPred_eq] at hv
  exacts [hv (hd v), absurd hv (not_lt.mpr (ha₂ v)), absurd hv (not_lt.mpr (ha₄ v)),
    absurd hv (not_lt.mpr (ha₆ v))]

/-- `discBadPrimes R = ∅` when the coefficients of `W` are `R`-integral and the discriminant
of the cubic comes from a squarefree element of `R` (with `R` a principal ideal domain, so
that squarefreeness gives `δ ∉ v²` for every `v`). -/
lemma discBadPrimes_eq_empty_of_squarefree (R : Type*) [CommRing R] [IsDedekindDomain R]
    [Algebra R K] [IsFractionRing R K] [IsPrincipalIdealRing R]
    (ha₂ : W.a₂ ∈ (algebraMap R K).range) (ha₄ : W.a₄ ∈ (algebraMap R K).range)
    (ha₆ : W.a₆ ∈ (algebraMap R K).range) {δ : R} (hδ : algebraMap R K δ = W.f.discr)
    (hsq : Squarefree δ) :
    W.discBadPrimes R = ∅ := by
  obtain ⟨a₂, ha₂⟩ := ha₂
  obtain ⟨a₄, ha₄⟩ := ha₄
  obtain ⟨a₆, ha₆⟩ := ha₆
  refine W.discBadPrimes_eq_empty R (fun v ↦ ?_) (fun v ↦ ?_) (fun v ↦ ?_) (fun v ↦ ?_)
  · rw [← ha₂]; exact v.valuation_le_one a₂
  · rw [← ha₄]; exact v.valuation_le_one a₄
  · rw [← ha₆]; exact v.valuation_le_one a₆
  · rw [← hδ]
    exact v.exp_neg_one_le_valuation_algebraMap (v.notMem_pow_two_of_squarefree hsq)

variable (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]
  {v : HeightOneSpectrum R}

open WithZero in
lemma exp_neg_one_le_valuation_discr_of_notMem_discBadPrimes (hv : v ∉ W.discBadPrimes R) :
    exp (-1 : ℤ) ≤ v.valuation K W.f.discr :=
  not_not.mp fun hne ↦ hv (.inl (.inl (.inl hne)))

lemma valuation_a₂_le_one_of_notMem_discBadPrimes (hv : v ∉ W.discBadPrimes R) :
    v.valuation K W.a₂ ≤ 1 :=
  not_lt.mp fun hlt ↦ hv (.inl (.inl (.inr hlt)))

lemma valuation_a₄_le_one_of_notMem_discBadPrimes (hv : v ∉ W.discBadPrimes R) :
    v.valuation K W.a₄ ≤ 1 :=
  not_lt.mp fun hlt ↦ hv (.inl (.inr hlt))

lemma valuation_a₆_le_one_of_notMem_discBadPrimes (hv : v ∉ W.discBadPrimes R) :
    v.valuation K W.a₆ ≤ 1 :=
  not_lt.mp fun hlt ↦ hv (.inr hlt)

lemma isIntegralAt_of_notMem_discBadPrimes [W.IsCharNeTwoNF] (hv : v ∉ W.discBadPrimes R) :
    W.IsIntegralAt (v.valuation K) :=
  isIntegralAt_of_isCharNeTwoNF (W.valuation_a₂_le_one_of_notMem_discBadPrimes R hv)
    (W.valuation_a₄_le_one_of_notMem_discBadPrimes R hv)
    (W.valuation_a₆_le_one_of_notMem_discBadPrimes R hv)

lemma notMem_discBadPrimes_of_notMem_badPrimes₂ (hv : v ∉ W.badPrimes₂ R) :
    v ∉ W.discBadPrimes R :=
  fun h ↦ hv (.inl h)

lemma valuation_two_eq_one_of_notMem_badPrimes₂ (hv : v ∉ W.badPrimes₂ R) :
    v.valuation K 2 = 1 :=
  not_not.mp fun hne ↦ hv (.inr hne)

/-- Away from `WeierstrassCurve.Affine.badPrimes₂`, the residue characteristic is odd. -/
lemma two_notMem_asIdeal_of_notMem_badPrimes₂ (hv : v ∉ W.badPrimes₂ R) :
    (2 : R) ∉ v.asIdeal := by
  have h := W.valuation_two_eq_one_of_notMem_badPrimes₂ R hv
  rw [← map_ofNat (algebraMap R K) 2] at h
  exact v.valuation_eq_one_iff_notMem.mp h

lemma discBadPrimes_subset_badPrimes₂ : W.discBadPrimes R ⊆ W.badPrimes₂ R :=
  Set.subset_union_left

open WithZero in
/-- The refined bad set is contained in the old one: away from `WeierstrassCurve.Affine.badPrimes`,
both `2` and `disc f` are `v`-adic units and the coefficients are `v`-integral. -/
lemma badPrimes₂_subset_badPrimes [W.IsCharNeTwoNF] : W.badPrimes₂ R ⊆ W.badPrimes R := by
  refine fun v hv ↦ by_contra fun hb ↦ ?_
  rcases hv with (((hd | h) | h) | h) | h2
  · exact hd <| (le_of_le_of_eq (exp_le_exp.mpr (by lia)) exp_zero).trans
      (W.valuation_discr_eq_one_of_notMem_badPrimes R hb).ge
  · exact hb (.inl (.inl (.inr h)))
  · exact hb (.inl (.inr h))
  · exact hb (.inr h)
  · exact hb (.inl (.inl (.inl (.inl h2))))

end BadPrimes

section SelmerGroupA

variable [W.IsElliptic] [W.IsCharNeTwoNF] (R : Type*) [CommRing R] [IsDedekindDomain R]
  [Algebra R K] [IsFractionRing R K] (S : Set (HeightOneSpectrum R))

/-- The class of `-1` lies in `A(S,2)` for every `S`: all its valuations vanish. -/
lemma neg_one_mem_selmerGroupA : (QuotientGroup.mk (-1 : W.Aˣ) : W.M) ∈ W.selmerGroupA R S := by
  rw [mem_selmerGroupA_unit_iff]
  intro p w hw
  set u := Units.map (AdjoinRoot.projFactor W.f_ne_zero W.squarefree_f p).toMonoidHom
    (-1 : W.Aˣ) with hu
  have hsq : u ^ 2 = 1 := by rw [hu, ← map_pow]; simp
  have h1 : w.valuationOfNeZero u = 1 := by
    have h := congrArg w.valuationOfNeZero hsq
    rw [map_pow, map_one] at h
    exact pow_eq_one_iff_left two_ne_zero |>.mp h
  rw [h1]
  simp

variable [(p : W.f.Factors) → Finite (ClassGroup (W.ringOfIntegersFactor R p))]
  [(p : W.f.Factors) → IsMulFG (W.ringOfIntegersFactor R p)ˣ]

/-- `A(S,2)` embeds into the product of the `2`-Selmer groups of the field factors, so its
order is bounded by the product of theirs. -/
theorem card_selmerGroupA_le_prod [Fintype W.f.Factors] (hS : S.Finite) :
    Nat.card (W.selmerGroupA R S) ≤ ∏ p : W.f.Factors, Nat.card (W.selmerGroupFactor R S p) := by
  have (p : W.f.Factors) : Finite (W.selmerGroupFactor R S p) :=
    W.finite_selmerGroupFactor R S hS p
  rw [← Nat.card_pi]
  refine Nat.card_le_card_of_injective
    (fun m p ↦ ⟨AdjoinRoot.modPowEquivPiFactors W.f_ne_zero W.squarefree_f 2 m.val p,
      (W.mem_selmerGroupA_iff R S m.val).mp m.prop p⟩) fun m m' h ↦ ?_
  refine Subtype.ext
    ((AdjoinRoot.modPowEquivPiFactors W.f_ne_zero W.squarefree_f 2).injective (funext fun p ↦ ?_))
  exact Subtype.ext_iff.mp (congrFun h p)

end SelmerGroupA

/-!
### Base change of the étale algebra and the local conditions

For a field extension `L/K`, the curve base-changes to `W⁄L` (Mathlib's
`WeierstrassCurve.baseChange`), the étale algebra to `(W⁄L).A = L[X]/(f)`, and the `x - T` map
to `μ : (W⁄L).Point → Units.ModPow (W⁄L).A 2`. The local condition at `L` is the preimage in
`Units.ModPow W.A 2` of the image of the local `x - T` map.
-/

section BaseChange

variable {L₀ : Type*} [Field L₀] (σ : K →+* L₀)

lemma map_f : (W.map σ).toAffine.f = W.f.map σ := by
  simp only [f, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_X,
    Polynomial.map_C, map_a₂, map_a₄, map_a₆]

instance [W.IsCharNeTwoNF] : (W.map σ).IsCharNeTwoNF where
  a₁ := by simp [map_a₁]
  a₃ := by simp [map_a₃]

lemma eval_map_f (x : K) : (W.map σ).toAffine.f.eval (σ x) = σ (W.f.eval x) := by
  rw [map_f, Polynomial.eval_map, Polynomial.eval₂_at_apply]

lemma map_fCofactor (x : K) :
    (W.fCofactor x).map σ = (W.map σ).toAffine.fCofactor (σ x) := by
  simp only [fCofactor, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul,
    Polynomial.map_X, Polynomial.map_C, map_a₂, map_a₄, map_add, map_mul, map_pow]

variable (L : Type*) [Field L] [Algebra K L]

instance [W.IsCharNeTwoNF] : (W⁄L).IsCharNeTwoNF :=
  inferInstanceAs (W.map (algebraMap K L)).IsCharNeTwoNF

lemma eval_baseChange_f (x : K) :
    (W⁄L).toAffine.f.eval (algebraMap K L x) = algebraMap K L (W.f.eval x) :=
  W.eval_map_f (algebraMap K L) x

lemma baseChange_fCofactor (x : K) :
    (W.fCofactor x).map (algebraMap K L) = (W⁄L).toAffine.fCofactor (algebraMap K L x) :=
  W.map_fCofactor (algebraMap K L) x

lemma baseChange_f : (W⁄L).toAffine.f = W.f.map (algebraMap K L) :=
  W.map_f (algebraMap K L)

lemma baseChange_discr_f : (W⁄L).toAffine.f.discr = algebraMap K L W.f.discr := by
  change (W.map (algebraMap K L)).toAffine.f.discr = _
  rw [discr_f, discr_f]
  simp only [map_a₂, map_a₄, map_a₆, map_sub, map_add, map_mul, map_pow, map_ofNat]

/-- Nonsingularity of a `K`-point is preserved and reflected by base change to `L`. This is
`map_nonsingular` stated for `W⁄L`, so that the proof terms it produces mention the
base-changed curve in the `W⁄L` spelling. -/
lemma nonsingular_baseChange {x y : K} :
    (W⁄L).toAffine.Nonsingular (algebraMap K L x) (algebraMap K L y) ↔ W.Nonsingular x y :=
  W.map_nonsingular (algebraMap K L).injective x y

/-- The base-change homomorphism `K[X]/(f) →+* L[X]/(f)` of étale algebras, as an instance of
`AdjoinRoot.map` (so that its API — `map_of`, `map_root`, `map_comp_map`, `mapRingEquiv` —
applies directly). -/
noncomputable def mapA : W.A →+* (W⁄L).toAffine.A :=
  AdjoinRoot.map (algebraMap K L) W.f (W⁄L).toAffine.f (W.baseChange_f L).dvd

@[simp]
lemma mapA_mk (p : K[X]) :
    W.mapA L (AdjoinRoot.mk W.f p) = AdjoinRoot.mk (W⁄L).toAffine.f (p.map (algebraMap K L)) :=
  AdjoinRoot.map_mk _ _ _

/-- The base-change map on square classes of units of the étale algebra. -/
noncomputable def localRes : W.M →* Units.ModPow (W⁄L).toAffine.A 2 :=
  Units.ModPow.map (W.mapA L).toMonoidHom 2

@[simp]
lemma localRes_mk (u : W.Aˣ) :
    W.localRes L (QuotientGroup.mk u) =
      QuotientGroup.mk (Units.map (W.mapA L).toMonoidHom u) :=
  rfl

lemma localRes_unit {a : W.A} (ha : IsUnit a) :
    W.localRes L (ha.unit : W.M) =
      ((ha.map (W.mapA L).toMonoidHom).unit : Units.ModPow (W⁄L).toAffine.A 2) := by
  rw [localRes, Units.ModPow.map_unit]

/-- The norm of the étale algebra is compatible with base change: the norm of `f` and `p` is
the resultant of the two polynomials, and resultants commute with ring homomorphisms. -/
lemma norm_mapA (a : W.A) :
    Algebra.norm L (W.mapA L a) = algebraMap K L (Algebra.norm K a) := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
  rw [mapA_mk, AdjoinRoot.norm_mk_eq_resultant (W⁄L).toAffine.monic_f,
    AdjoinRoot.norm_mk_eq_resultant W.monic_f, W.baseChange_f,
    natDegree_map_eq_of_injective (algebraMap K L).injective,
    natDegree_map_eq_of_injective (algebraMap K L).injective, resultant_map_map]

/-- The norm map on square classes is compatible with base change. -/
lemma normM_localRes (m : W.M) :
    normM (W := (W⁄L).toAffine) (W.localRes L m) =
      Units.ModPow.map (algebraMap K L).toMonoidHom 2 (W.normM m) := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective _ m
  simp only [QuotientGroup.mk'_apply, localRes_mk, normM, Units.ModPow.map_mk]
  exact congrArg _ (Units.ext (by simpa using W.norm_mapA L u))

-- Base change of the étale algebra along an isomorphism of fields is an isomorphism:
-- `mapA` is (definitionally) `AdjoinRoot.map`, which `AdjoinRoot.mapRingEquiv` upgrades.
private lemma bijective_mapA_of_bijective_algebraMap (h : Function.Bijective (algebraMap K L)) :
    Function.Bijective (W.mapA L) :=
  (AdjoinRoot.mapRingEquiv (RingEquiv.ofBijective (algebraMap K L) h) W.f (W⁄L).toAffine.f
    (by rw [W.baseChange_f]; exact Associated.refl _)).bijective

lemma baseChange_self : (W⁄K).toAffine = W := by
  change W.map (algebraMap K K) = W
  rw [show algebraMap K K = RingHom.id K from Algebra.algebraMap_self]
  exact W.map_id

section PointMap

variable [DecidableEq K] [DecidableEq L]

/-- Transport of points along an equality of Weierstrass curves. -/
def Point.congr {W₁ W₂ : Affine K} (h : W₁ = W₂) : W₁.Point ≃+ W₂.Point := by
  subst h; exact AddEquiv.refl _

lemma Point.congr_zero {W₁ W₂ : Affine K} (h : W₁ = W₂) :
    Point.congr h (0 : W₁.Point) = 0 := by subst h; rfl

lemma Point.congr_some {W₁ W₂ : Affine K} (h : W₁ = W₂) {x y : K}
    (hp : W₁.Nonsingular x y) :
    Point.congr h (Point.some x y hp) = Point.some x y (h ▸ hp) := by subst h; rfl

/-- The base-change homomorphism on points, `E(K) →+ E(L)`: Mathlib's
`WeierstrassCurve.Affine.Point.map`, aligned with the plain base change `W⁄L` via
`baseChange_self`. -/
noncomputable def pointMap : W.Point →+ (W⁄L).toAffine.Point :=
  (Point.map (W' := W) (Algebra.ofId K L)).comp
    (Point.congr (W.baseChange_self).symm).toAddMonoidHom

lemma pointMap_zero : W.pointMap L 0 = 0 := by
  simp [pointMap, Point.congr_zero]

lemma pointMap_some {x y : K} (h : W.Nonsingular x y) :
    W.pointMap L (Point.some x y h) =
      Point.some (W' := (W⁄L).toAffine) (algebraMap K L x) (algebraMap K L y)
        ((W.nonsingular_baseChange L).mpr h) := by
  rw [pointMap, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, Point.congr_some,
    Point.map_some]
  rfl

/-- The base change of points along a field extension `K → L` is injective. -/
lemma pointMap_injective : Function.Injective (W.pointMap L) := by
  rw [pointMap]
  exact (Point.map_injective _).comp (Point.congr _).injective

end PointMap

variable [W.IsElliptic] [W.IsCharNeTwoNF]

instance : (W⁄L).IsElliptic := inferInstanceAs (W.map (algebraMap K L)).IsElliptic

variable [DecidableEq L]

/-- The local `2`-descent condition at the extension field `L` of `K` (in the applications,
`L` is a completion of `K`): the subgroup of square classes in the étale algebra of `W`
whose image over `L` comes from an `L`-point of the curve. -/
noncomputable def localCondition : Subgroup W.M :=
  ((μ (W := (W⁄L).toAffine)).range).comap (W.localRes L)

lemma mem_localCondition_iff {m : W.M} :
    m ∈ W.localCondition L ↔ W.localRes L m ∈ (μ (W := (W⁄L).toAffine)).range :=
  Subgroup.mem_comap

/-- Over an algebraically closed field extension, the image of the local descent map is
trivial: every unit of the étale algebra is a square. -/
theorem card_range_μ_of_isAlgClosed [IsAlgClosed L] :
    Nat.card (μ (W := (W⁄L).toAffine)).range = 1 := by
  -- every unit of a field factor of the étale algebra is a square
  have hfac (p : (W⁄L).toAffine.f.Factors) :
      Subsingleton (Units.ModPow (AdjoinRoot (p : L[X])) 2) :=
    Units.ModPow.subsingleton_of_isAlgClosed_of_isIntegral L _ two_ne_zero
  -- hence the ambient group of square classes, and with it the image of `μ`, is trivial
  have hsub : Subsingleton (Units.ModPow (W⁄L).toAffine.A 2) :=
    (AdjoinRoot.modPowEquivPiFactors (W⁄L).toAffine.f_ne_zero
      (W⁄L).toAffine.squarefree_f 2).toEquiv.subsingleton
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨1⟩⟩

variable [DecidableEq K]

/-- The local restriction map is compatible with the `x - T` maps: the square class of
`x - T` restricts to that of `σ(x) - T`, and likewise for the modified class at a
`2`-torsion `x`-coordinate. -/
theorem localRes_μX (x : K) :
    W.localRes L (W.μX x) = μX (W := (W⁄L).toAffine) (algebraMap K L x) := by
  rcases eq_or_ne (W.f.eval x) 0 with hx | hx
  · have hxL : (W⁄L).toAffine.f.eval (algebraMap K L x) = 0 := by
      rw [W.eval_baseChange_f, hx, map_zero]
    rw [μX_of_eval_f_eq_zero hxL, μX_of_eval_f_eq_zero hx, localRes_unit]
    refine congrArg _ (Units.ext ?_)
    rw [IsUnit.unit_spec, IsUnit.unit_spec]
    simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, mapA_mk, Polynomial.map_add,
      Polynomial.map_sub, Polynomial.map_C, Polynomial.map_X, W.baseChange_fCofactor]
  · have hxL : (W⁄L).toAffine.f.eval (algebraMap K L x) ≠ 0 := by
      rw [W.eval_baseChange_f]
      exact fun h0 ↦ hx ((map_eq_zero _).mp h0)
    rw [μX_of_eval_f_ne_zero hxL, μX_of_eval_f_ne_zero hx, localRes_unit]
    refine congrArg _ (Units.ext ?_)
    rw [IsUnit.unit_spec, IsUnit.unit_spec]
    simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, mapA_mk, Polynomial.map_sub,
      Polynomial.map_C, Polynomial.map_X]

/-- Naturality of the descent map under base change: restricting square classes after the
global `μ` is applying the local `μ` after the base change of points. -/
theorem localRes_comp_μ :
    (W.localRes L).comp (μ (W := W)) =
      (μ (W := (W⁄L).toAffine)).comp (AddMonoidHom.toMultiplicative (W.pointMap L)) := by
  refine MonoidHom.ext fun P' ↦ ?_
  obtain ⟨P, rfl⟩ := Multiplicative.ofAdd.surjective P'
  simp only [MonoidHom.comp_apply, AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd,
    μ_apply]
  cases P with
  | zero =>
      rw [show (Point.zero : W.Point) = 0 from rfl, μ₀_zero, map_one, W.pointMap_zero L,
        μ₀_zero (W := (W⁄L).toAffine)]
  | some x y hP =>
      rw [μ₀_some, W.pointMap_some L hP, μ₀_some (W := (W⁄L).toAffine), W.localRes_μX L x]

/-- The image of the global descent map `μ` satisfies the local condition at every extension
field: this is formal from the naturality `localRes_comp_μ`. -/
theorem range_μ_le_localCondition : (μ (W := W)).range ≤ W.localCondition L := by
  rw [localCondition, ← Subgroup.map_le_iff_le_comap, MonoidHom.map_range, localRes_comp_μ]
  rintro _ ⟨P, rfl⟩
  exact ⟨_, rfl⟩

-- Under base change along an isomorphism, the descent image over `L` is the image of the
-- descent image over `K` under the local restriction of square classes.
private lemma range_μ_of_bijective_algebraMap (h : Function.Bijective (algebraMap K L)) :
    (μ (W := (W⁄L).toAffine)).range = Subgroup.map (W.localRes L) (μ (W := W)).range := by
  -- along an isomorphism, base change of points is surjective; the rest is formal from
  -- the naturality `localRes_comp_μ`
  have hpm : Function.Surjective (W.pointMap L) := by
    rintro (_ | ⟨x, y, hP⟩)
    · exact ⟨0, W.pointMap_zero L⟩
    · obtain ⟨x', rfl⟩ := h.2 x
      obtain ⟨y', rfl⟩ := h.2 y
      exact ⟨Point.some x' y' ((W.nonsingular_baseChange L).mp hP), W.pointMap_some L _⟩
  have hsurj : Function.Surjective (AddMonoidHom.toMultiplicative (W.pointMap L)) :=
    fun P ↦ (hpm P.toAdd).imp fun _ hQ ↦ congrArg Multiplicative.ofAdd hQ
  rw [MonoidHom.map_range, localRes_comp_μ, ← MonoidHom.map_range,
    MonoidHom.range_eq_top.mpr hsurj, ← MonoidHom.range_eq_map]

/-- If the base change is along an isomorphism, then the local descent map has the same
image size as the global one (via the induced isomorphism of the étale algebras). -/
theorem card_range_μ_of_bijective_algebraMap (h : Function.Bijective (algebraMap K L)) :
    Nat.card (μ (W := (W⁄L).toAffine)).range = Nat.card (μ (W := W)).range := by
  have hM := Units.ModPow.bijective_map (φ := (W.mapA L).toMonoidHom)
    (W.bijective_mapA_of_bijective_algebraMap L h) 2
  rw [W.range_μ_of_bijective_algebraMap L h,
    Nat.card_congr (Subgroup.equivMapOfInjective (μ.range) (W.localRes L) hM.1).symm.toEquiv]

/-- If the base change is along an isomorphism, then the `2`-torsion of the group of points
has the same size over `L` as over `K` (the roots of `f` correspond). -/
theorem card_ker_nsmul_two_baseChange (h : Function.Bijective (algebraMap K L)) :
    Nat.card (nsmulAddMonoidHom (α := (W⁄L).toAffine.Point) 2).ker =
      Nat.card (nsmulAddMonoidHom (α := W.Point) 2).ker := by
  rw [(W⁄L).toAffine.card_ker_nsmul_two, W.card_ker_nsmul_two]
  refine congrArg (· + 1) (Nat.card_congr (Equiv.ofBijective
    (fun x ↦ ⟨algebraMap K L x, by rw [W.eval_baseChange_f, x.prop, map_zero]⟩) ⟨?_, ?_⟩)).symm
  · exact fun a b hab ↦ Subtype.ext (h.1 (Subtype.ext_iff.mp hab))
  · intro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := h.2 y
    exact ⟨⟨x, h.1 (by rw [← W.eval_baseChange_f, hy, map_zero])⟩, rfl⟩

end BaseChange

/-!
### The local image at a real place

Over `ℝ` the étale algebra of the curve is `ℝ × ℂ` (when `f` has one real root) or `ℝ³` (when
`f` has three real roots). The image of the descent map consists of the sign patterns of the
`x - θᵢ` that occur on the region `{f ≥ 0}` — equivalently the classes of the `2`-torsion
points together with the trivial class — and this is a subgroup of index `2` in the full
`2`-torsion. The sign analysis is elementary (no completions or covers are involved), so we
carry it out over `ℝ` directly and transport it to a real completion by the isomorphism
`v.Completion ≃+* ℝ`.
-/

section RealPlace

/- The square-class sign layer lives in `EllipticCurves.Mathlib.RealEtale`: for a nonzero squarefree
real polynomial `f`, the square class of a unit of `ℝ[X]/(f)` is trivial exactly when its value
at every real root of `f` is nonnegative (`Polynomial.mk_eq_one_iff_forall_eval_nonneg`, from the
sign decomposition `Polynomial.modPowEtaleEquiv`). The descent map below is one consumer. -/

variable (W' : Affine ℝ)

-- The real roots of `f`, as a type (`W'` is fixed throughout the section).
local notation "𝓡" => {x : ℝ // W'.f.eval x = 0}

-- The value of the torsion representative of `μX x` at a root `e` of `f` (instance-free); the
-- generic value `x - e` is `Polynomial.modPowEtaleEquiv_mk_C_sub_X_apply` (via `etaleEvalHom`).
private lemma eval_projFactor_torsion (x : ℝ) {e : ℝ} (he : W'.f.eval e = 0) :
    (etaleEvalHom W'.f (AdjoinRoot.mk W'.f (C x - X + W'.fCofactor x))).1 ⟨e, he⟩ =
      x - e + (W'.fCofactor x).eval e := by
  rw [etaleEvalHom_mk_fst]
  simp

-- At a root `e` distinct from the `2`-torsion `x`-coordinate, the cofactor `f / (X - x)`
-- vanishes (as `f e = 0` and `e ≠ x`), so the torsion value at `e` is just `x - e`.
private lemma eval_projFactor_torsion_ne {x e : ℝ} (hx : W'.f.eval x = 0)
    (he : W'.f.eval e = 0) (hxe : e ≠ x) :
    (etaleEvalHom W'.f (AdjoinRoot.mk W'.f (C x - X + W'.fCofactor x))).1 ⟨e, he⟩ = x - e := by
  rw [eval_projFactor_torsion]
  have h0 := congrArg (Polynomial.eval e) (W'.fCofactor_mul_eq x)
  simp only [eval_mul, eval_sub, eval_X, eval_C, hx, he, sub_zero] at h0
  rw [(mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hxe), add_zero]

/- The descent layer: the sign-class lemmas above are applied to `g = W'.f`, and combined with
the values of the `x - T` map `μX` at the real roots to compute the image of `μ` over `ℝ`. -/

-- Finiteness of the real roots and of the quadratic factors of `f`, available throughout.
instance : Finite 𝓡 := (finite_setOfPred_isRoot W'.f_ne_zero).to_subtype
noncomputable instance : Fintype 𝓡 := Fintype.ofFinite _
instance : Finite W'.f.Factors := Polynomial.Factors.finite W'.f_ne_zero
noncomputable instance : Fintype W'.f.Factors := Fintype.ofFinite _
noncomputable instance : Fintype {p : W'.f.Factors // (p : ℝ[X]).natDegree = 2} :=
  Fintype.ofFinite _

-- The real roots have a smallest element (`f` has at least one root).
private lemma exists_min_root (hpos : 0 < Nat.card 𝓡) :
    ∃ e₀ : 𝓡, ∀ e : 𝓡, (e₀ : ℝ) ≤ e := by
  have : Nonempty 𝓡 := (Nat.card_pos_iff.mp hpos).1
  exact ⟨Finset.univ.min' Finset.univ_nonempty,
    fun e ↦ Subtype.coe_le_coe.mpr (Finset.min'_le _ e (Finset.mem_univ e))⟩

variable [W'.IsElliptic] [W'.IsCharNeTwoNF]

instance : Finite W'.M :=
  Finite.of_equiv _ (modPowEtaleEquiv W'.f_ne_zero W'.squarefree_f).symm.toEquiv

-- A real cubic has one or three real roots (`#roots + 2·#(quadratic factors) = 3`).
private lemma card_roots_eq_one_or_three :
    Nat.card 𝓡 = 1 ∨ Nat.card 𝓡 = 3 := by
  have h := Polynomial.card_realRoots_add_card_deg2 W'.f_ne_zero W'.squarefree_f
  rw [W'.natDegree_f, ← Nat.card_eq_fintype_card] at h
  lia

-- A negative value at some root obstructs triviality of the square class.
private lemma unit_class_ne_one_of_evalRoot_neg {a : W'.A} (ha : IsUnit a) {e : ℝ}
    (he : W'.f.eval e = 0) (hlt : (etaleEvalHom W'.f a).1 ⟨e, he⟩ < 0) :
    (QuotientGroup.mk ha.unit : W'.M) ≠ 1 := fun hone ↦
  absurd ((mk_eq_one_iff_forall_eval_nonneg W'.f_ne_zero W'.squarefree_f ha).mp hone ⟨e, he⟩)
    (not_le.mpr hlt)

-- Norm kernel: the product of the sign entries of any element of the descent image is trivial.
private lemma prod_modPowEtaleEquiv_μ_eq_one {t : W'.M} (ht : t ∈ (μ (W := W')).range) :
    (∏ e, modPowEtaleEquiv W'.f_ne_zero W'.squarefree_f t e) = 1 := by
  rw [Polynomial.prod_modPowEtaleEquiv]
  exact (congrArg (Units.ModPow.realEquivOfEven two_ne_zero even_two)
    (MonoidHom.mem_ker.mp (range_μ_le_ker_normM ht))).trans (map_one _)

-- Smallest-root kernel: the sign entry, at the smallest real root `e₀`, of the descent class of
-- any point is trivial. Otherwise the sign would be nontrivial at `e₀` and hence (the value being
-- monotone along the roots, via `eval_projFactor_torsion_ne`) at every root, contradicting the
-- trivial product over an odd number of roots.
private lemma modPowEtaleEquiv_μ₀_smallest_eq_one {e₀ : 𝓡} (hmin : ∀ e : 𝓡, (e₀ : ℝ) ≤ e)
    (hodd : Odd (Nat.card 𝓡)) (P : W'.Point) :
    modPowEtaleEquiv W'.f_ne_zero W'.squarefree_f (W'.μ₀ P) e₀ = 1 := by
  set Φ := modPowEtaleEquiv W'.f_ne_zero W'.squarefree_f with hΦ
  rcases P with _ | ⟨x, y, h⟩
  · change Φ (1 : W'.M) e₀ = 1; rw [map_one]; rfl
  have hprod : (∏ e, Φ (W'.μ₀ (.some x y h)) e) = 1 :=
    W'.prod_modPowEtaleEquiv_μ_eq_one ⟨.ofAdd (.some x y h), rfl⟩
  rw [Nat.card_eq_fintype_card] at hodd
  obtain ⟨e', he'⟩ := exists_eq_one_of_prod_eq_one_of_odd _ hodd hprod
  rw [μ₀_some, hΦ] at he' ⊢
  rcases eq_or_ne (W'.f.eval x) 0 with hx0 | hx0
  · rw [μX_of_eval_f_eq_zero hx0, modPowEtaleEquiv_mk_apply] at he' ⊢
    rcases eq_or_ne (e₀ : ℝ) x with he0 | he0
    · rcases eq_or_ne (e' : ℝ) x with he'x | he'x
      · rwa [show e₀ = e' from Subtype.ext (he0.trans he'x.symm)]
      · rw [W'.eval_projFactor_torsion_ne hx0 e'.prop he'x] at he'
        exact absurd (le_antisymm (by linarith) (he0 ▸ hmin e')) he'x
    · rw [W'.eval_projFactor_torsion_ne hx0 e₀.prop he0]
      linarith [hmin ⟨x, hx0⟩]
  · rw [μX_of_eval_f_ne_zero hx0, modPowEtaleEquiv_mk_C_sub_X_apply] at he' ⊢
    exact (hmin e').trans he'

-- Upper bound: every element of the descent image is, under the sign iso, both norm-trivial and
-- trivial at the smallest root — the intersection of the two kernels.
private lemma mem_kernels_of_mem_range {e₀ : 𝓡} (hmin : ∀ e : 𝓡, (e₀ : ℝ) ≤ e)
    (hodd : Odd (Nat.card 𝓡)) {t : W'.M} (ht : t ∈ (μ (W := W')).range) :
    (∏ e, modPowEtaleEquiv W'.f_ne_zero W'.squarefree_f t e) = 1 ∧
      modPowEtaleEquiv W'.f_ne_zero W'.squarefree_f t e₀ = 1 := by
  refine ⟨W'.prod_modPowEtaleEquiv_μ_eq_one ht, ?_⟩
  obtain ⟨g, rfl⟩ := MonoidHom.mem_range.mp ht
  exact W'.modPowEtaleEquiv_μ₀_smallest_eq_one hmin hodd g.toAdd

-- Transport the image by the sign iso and bound its size by the number of admissible patterns.
private lemma card_range_μ_le_card_patterns {e₀ : 𝓡} (hmin : ∀ e : 𝓡, (e₀ : ℝ) ≤ e)
    (hodd : Odd (Nat.card 𝓡)) :
    Nat.card (μ (W := W')).range ≤
      Nat.card {s : 𝓡 → Multiplicative (ZMod 2) // (∏ e, s e) = 1 ∧ s e₀ = 1} := by
  set Φ := modPowEtaleEquiv W'.f_ne_zero W'.squarefree_f
  set S : Subgroup (𝓡 → Multiplicative (ZMod 2)) :=
    (μ (W := W')).range.map (Φ : W'.M →* _) with hS
  set T : Set (𝓡 → Multiplicative (ZMod 2)) :=
    {s | (∏ e, s e) = 1 ∧ s e₀ = 1}
  have hcard : Nat.card (μ (W := W')).range = Nat.card S :=
    Nat.card_congr ((μ (W := W')).range.equivMapOfInjective _ Φ.injective).toEquiv
  have hST : (S : Set _) ⊆ T := by
    intro s hs
    rw [SetLike.mem_coe, hS, Subgroup.mem_map] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    exact W'.mem_kernels_of_mem_range hmin hodd ht
  rw [hcard]
  exact Nat.card_le_card_of_injective (Set.inclusion hST) (Set.inclusion_injective hST)

-- Lower bound: with three real roots the image is nontrivial — the class of the `2`-torsion point
-- `(e₀, 0)` (`e₀` the smallest root) is nontrivial, witnessed by its value `e₀ - e < 0` at any
-- other root `e`.
private lemma two_le_card_range_μ (hc : Nat.card 𝓡 = 3) :
    2 ≤ Nat.card (μ (W := W')).range := by
  obtain ⟨e₀, hmin⟩ := W'.exists_min_root (by rw [hc]; norm_num)
  obtain ⟨e, hne⟩ := Fintype.exists_ne_of_one_lt_card
    (by rw [← Nat.card_eq_fintype_card, hc]; norm_num) e₀
  have hmem : W'.μX (e₀ : ℝ) ∈ (μ (W := W')).range :=
    MonoidHom.mem_range.mpr ⟨.ofAdd (.some _ 0 (W'.nonsingular_of_eval_f_eq_zero e₀.prop)), rfl⟩
  have hne1 : W'.μX (e₀ : ℝ) ≠ 1 := by
    rw [μX_of_eval_f_eq_zero e₀.prop]
    refine W'.unit_class_ne_one_of_evalRoot_neg _ e.prop ?_
    rw [W'.eval_projFactor_torsion_ne e₀.prop e.prop (fun heq ↦ hne (Subtype.ext heq))]
    have h1 : (e₀ : ℝ) ≤ e := hmin e
    have h2 : (e₀ : ℝ) ≠ e := fun heq ↦ hne (Subtype.ext heq.symm)
    linarith [lt_of_le_of_ne h1 h2]
  exact Finite.one_lt_card_iff_nontrivial.mpr
    ⟨⟨_, hmem⟩, 1, fun heq ↦ hne1 (congrArg Subtype.val heq)⟩

/-- The local descent identity at the real place: `2·#(im μ_ℝ) = #E(ℝ)[2]`. The étale algebra is
`ℝ × ℂ` (one real root) or `ℝ³` (three real roots), and under `modPowEtaleEquiv` the image is a
subgroup of the sign patterns that are norm-even and trivial at the smallest root; by
`card_range_μ_le_card_patterns` that subgroup has size `≤ 1` resp. `≤ 2`, and `two_le_card_range_μ`
gives `≥ 2` in the second case. -/
theorem two_mul_card_range_μ_real :
    2 * Nat.card (μ (W := W')).range =
      Nat.card (nsmulAddMonoidHom (α := W'.Point) 2).ker := by
  rw [W'.card_ker_nsmul_two]
  have hdich := W'.card_roots_eq_one_or_three
  obtain ⟨e₀, hmin⟩ := W'.exists_min_root (by rcases hdich with h | h <;> rw [h] <;> norm_num)
  have hodd : Odd (Nat.card 𝓡) := by
    rcases hdich with h | h <;> rw [h] <;> norm_num
  have hup := W'.card_range_μ_le_card_patterns hmin hodd
  rcases hdich with h | h
  · have him : Nat.card (μ (W := W')).range = 1 := le_antisymm
      (hup.trans_eq (card_prodEvalKer_one (by rw [← Nat.card_eq_fintype_card]; exact h) e₀))
      Nat.card_pos
    rw [h, him]
  · have him : Nat.card (μ (W := W')).range = 2 := le_antisymm
      (hup.trans_eq (card_prodEvalKer_three (by rw [← Nat.card_eq_fintype_card]; exact h) e₀))
      (W'.two_le_card_range_μ h)
    rw [h, him]

end RealPlace

section InfinitePlace

open NumberField

variable [W.IsElliptic] [W.IsCharNeTwoNF]

/-- The size of the local image at a real place: `#(im μ_v) = #E(ℝ)[2] / 2` (that is, `2` if
the cubic has three real roots, and `1` otherwise).

Proof by transport of the sign analysis over `ℝ` (`two_mul_card_range_μ_real`) along the
isomorphism `v.Completion ≃+* ℝ`: base change is along an isomorphism, so both the image of
the descent map (`card_range_μ_of_bijective_algebraMap`) and the `2`-torsion of the group of
points (`card_ker_nsmul_two_baseChange`) keep their size. -/
theorem card_range_μ_completion_isReal {v : InfinitePlace K} [DecidableEq v.Completion]
    (hv : v.IsReal) :
    2 * Nat.card (μ (W := (W⁄v.Completion).toAffine)).range =
      Nat.card (nsmulAddMonoidHom (α := (W⁄v.Completion).toAffine.Point) 2).ker := by
  classical
  set W' := (W⁄v.Completion).toAffine
  let e := InfinitePlace.Completion.ringEquivRealOfIsReal hv
  let : Algebra v.Completion ℝ := (e : v.Completion →+* ℝ).toAlgebra
  have hbij : Function.Bijective (algebraMap v.Completion ℝ) := e.bijective
  rw [← W'.card_range_μ_of_bijective_algebraMap (L := ℝ) hbij,
    ← W'.card_ker_nsmul_two_baseChange (L := ℝ) hbij]
  exact (W'⁄ℝ).toAffine.two_mul_card_range_μ_real

/-- The local image at a complex place is trivial: over an algebraically closed field, every
unit of the étale algebra is a square, so the whole group of square classes is trivial. -/
theorem card_range_μ_completion_isComplex {v : InfinitePlace K} [DecidableEq v.Completion]
    (hv : v.IsComplex) :
    Nat.card (μ (W := (W⁄v.Completion).toAffine)).range = 1 := by
  have halg : IsAlgClosed v.Completion :=
    .of_ringEquiv' (InfinitePlace.Completion.ringEquivComplexOfIsComplex hv).symm
  exact W.card_range_μ_of_isAlgClosed v.Completion

end InfinitePlace

/-!
### The 2-Selmer group
-/

section SelmerGroup

variable [W.IsElliptic] [W.IsCharNeTwoNF]
  (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]
  {ι : Type*} (Loc : ι → Type*) [(i : ι) → Field (Loc i)] [(i : ι) → Algebra K (Loc i)]

open scoped Classical in
/-- The **2-Selmer group** of `W`, relative to a Dedekind domain `R` with fraction field `K`
and an auxiliary family `Loc` of `K`-fields: the square classes in the étale algebra that are
in the kernel of the norm map and satisfy the local conditions at the completions of `K` at
all finite places of `R` and at all members of `Loc`.

For a number field `F` (with `R = 𝓞 F` and `Loc` the family of completions at the infinite
places), this is the classical 2-Selmer group of `W`, the group of everywhere locally solvable
2-coverings of `W`. -/
noncomputable def selmerGroup₂ : Subgroup W.M :=
  (normM (W := W)).ker ⊓ (⨅ v : HeightOneSpectrum R, W.localCondition (v.adicCompletion K))
    ⊓ ⨅ i, W.localCondition (Loc i)

open scoped Classical in
lemma mem_selmerGroup₂_iff {m : W.M} :
    m ∈ W.selmerGroup₂ R Loc ↔ W.normM m = 1 ∧
      (∀ v : HeightOneSpectrum R, m ∈ W.localCondition (v.adicCompletion K)) ∧
      ∀ i, m ∈ W.localCondition (Loc i) := by
  simp [selmerGroup₂, Subgroup.mem_iInf, and_assoc, MonoidHom.mem_ker]

variable [DecidableEq K]

/-- The image of the descent map `μ` is contained in the 2-Selmer group. Since
`ker μ = 2 • E(K)` (`ker_μ_eq`), this identifies `E(K)/2E(K)` with a subgroup of the
2-Selmer group. -/
theorem range_μ_le_selmerGroup₂ : (μ (W := W)).range ≤ W.selmerGroup₂ R Loc := by
  classical
  exact le_inf (le_inf range_μ_le_ker_normM <| le_iInf fun _ ↦ W.range_μ_le_localCondition _) <|
    le_iInf fun _ ↦ W.range_μ_le_localCondition _

/-- The size of the image of `μ` in terms of the rank and the rational 2-torsion:
`im μ ≅ E(K)/2E(K)`, which for a finitely generated `E(K)` has order
`2 ^ rank E(K) * #E(K)[2]`. -/
theorem card_range_μ [IsAddFG W.Point] :
    Nat.card (μ (W := W)).range =
      2 ^ Module.finrank ℤ W.Point * Nat.card (nsmulAddMonoidHom (α := W.Point) 2).ker := by
  rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange (μ (W := W))).toEquiv, ker_μ_eq,
    ← Subgroup.index_eq_card, AddSubgroup.index_toSubgroup,
    AddSubgroup.index_range_nsmul_of_fg _ two_ne_zero]

/-- **The rank bound from a 2-Selmer group**: any subgroup of `Units.ModPow W.A 2` that is
finite and contains the image of `μ` bounds the rank of `E(K)` from above, via
`2 ^ rank E(K) * #E(K)[2] ≤ #S`. Applies in particular to `S = W.selmerGroup₂ R Loc`
(`range_μ_le_selmerGroup₂`) once the latter is known to be finite. -/
theorem pow_rank_le_card_of_range_μ_le [IsAddFG W.Point] {S : Subgroup W.M} [Finite S]
    (h : (μ (W := W)).range ≤ S) :
    2 ^ Module.finrank ℤ W.Point * Nat.card (nsmulAddMonoidHom (α := W.Point) 2).ker ≤
      Nat.card S := by
  rw [← W.card_range_μ]
  exact Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective h)

end SelmerGroup

end WeierstrassCurve.Affine

end

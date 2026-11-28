/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

public import Mathlib

/-!
# Material for Mathlib

This file collects general-purpose results developed for `EllipticCurves.DescentMap`,
`EllipticCurves.WeakMordellWeil`, `EllipticCurves.Mathlib.FormalGroup`,
`EllipticCurves.Mathlib.EllipticCurvePoint` and the formal-group files in
`EllipticCurves/WeierstrassFormalGroup/` that have nothing to do with elliptic curves and look like
candidates for Mathlib. The material on polynomials and `AdjoinRoot` is in
`EllipticCurves.Mathlib.Polynomial`, the material on number fields in
`EllipticCurves.Mathlib.NumberField`.

* `MonoidHom.ofMapMulMulEqOne`: build a `MonoidHom` from `f 1 = 1` and
  `a * b * c = 1 → f a * f b * f c = 1`.
* `IsOfFinOrder.eq_one_of_forall_prime_pow_eq_one`: an element of finite order is trivial if the
  monoid has no element of prime order.
* `vieta_formula_cubic`: Vieta's formulas for a cubic with two known distinct roots.
* `WithZero.natCast_dvd_of_pow_eq_exp`: a `k`-th power in `Mᵐ⁰` equal to `exp n` has
  `(k : M) ∣ n`.
* `Valuation.map_eval_eq_of_one_lt` and `Valuation.le_one_of_root_monic`: dominance of the
  leading term of a monic polynomial with integral coefficients, and integrality of its roots;
  `Valuation.map_sq_add_mul_add_of_one_lt` is the quadratic case, for any ring and a valuation
  with values in a monoid.
  `Valuation.eq_one_of_mul_eq_one`: a factor of a unit is a unit, provided both factors are
  integral.
* `IsDedekindDomain.HeightOneSpectrum.finite_setOf_valuation_ne_one`,
  `IsDedekindDomain.HeightOneSpectrum.primesAbove` and its finiteness
  `IsDedekindDomain.HeightOneSpectrum.primesAbove_finite`, `IsDedekindDomain.selmerGroupAbove`,
  `IsDedekindDomain.HeightOneSpectrum.valuationOfNeZero_eq_iff`,
  `IsDedekindDomain.HeightOneSpectrum.toAdd_valuationOfNeZero_eq_log`,
  `IsDedekindDomain.HeightOneSpectrum.valuationOfNeZero_surjective`,
  `IsDiscreteValuationRing.exists_unitsMap_eq_of_valuationOfNeZero_eq_one` (an element of
  valuation `1` comes from a unit of the discrete valuation ring),
  `IsDedekindDomain.HeightOneSpectrum.dvd_toAdd_valuationOfNeZero`,
  `IsDedekindDomain.HeightOneSpectrum.valuationOfNeZeroMod_mk` and
  `IsDedekindDomain.HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff`, which turns the Selmer
  condition into a divisibility of valuations, and `IsDedekindDomain.mk_mem_selmerGroup_iff`, its
  form for membership in the Selmer group; `Set.integer_mono` and `Set.unit_mono`, monotonicity
  of the `S`-integers and `S`-units in `S`. (`Mathlib.RingTheory.DedekindDomain.SelmerGroup` has a
  `TODO` about the `Multiplicative`/`Additive` defeq abuse in
  `IsDedekindDomain.HeightOneSpectrum.valuationOfNeZeroMod` and provides no API for it.)
* `Units.ModPow.surjective_map`, `Units.ModPow.injective_map_iff` and
  `Units.ModPow.injective_map`: surjectivity and injectivity of the map on `n`-th power classes
  induced by a homomorphism. `Units.ModPow.subsingleton_of_isAlgClosed` and
  `Units.ModPow.subsingleton_of_isAlgClosed_of_isIntegral`: the group of `n`-th power classes of
  units is trivial over an algebraically closed field and over a domain integral over one.
* `Matrix.det_blockDiagonal'` and `LinearMap.det_pi'`: determinants on (dependent) products
  decompose as products.
* `Submodule.finrank_eq_card_of_linearIndependent`: a submodule containing a linearly
  independent family whose size bounds the rank of the ambient module has rank that size.
* `MulEquiv.squarefree_iff` and `Squarefree.map`: transport of squarefreeness along a
  multiplicative equivalence.
* `Units.instHasUniqueRoots`: the units of a monoid with unique roots have unique roots.
* `Finset.exists_eq_one_of_sum_eq_one`: a sum of nonnegative integers equal to `1` has
  exactly one nonzero term.
-/

@[expose] public section

section Group

variable {G H : Type*} [Group G] [Group H]

/-- A map `f` between groups with `f 1 = 1` that sends triples with product `1` to triples
with product `1` is a homomorphism. Useful when a map is naturally defined via a symmetric
ternary relation, like collinearity on a cubic curve. -/
@[to_additive /-- A map `f` between additive groups with `f 0 = 0` that sends triples with
sum `0` to triples with sum `0` is a homomorphism. Useful when a map is naturally defined via
a symmetric ternary relation, like collinearity on a cubic curve. -/]
def MonoidHom.ofMapMulMulEqOne {f : G → H} (hf₁ : f 1 = 1)
    (hf : ∀ a b c, a * b * c = 1 → f a * f b * f c = 1) :
    G →* H :=
  .ofMapMulInv f fun x y ↦ by
    have (x : G) : f x⁻¹ = (f x)⁻¹ := by
      rw [← mul_eq_one_iff_eq_inv', ← mul_one (_ * _)]
      nth_rewrite 1 [← hf₁]
      exact hf _ _ _ <| by group
    rw [eq_mul_inv_iff_mul_eq, eq_comm, ← inv_mul_eq_one, ← mul_assoc, ← this]
    exact hf _ _ _ <| by group

@[to_additive (attr := simp)]
lemma MonoidHom.coe_ofMapMulMulEqOne {f : G → H} (hf₁ : f 1 = 1)
    (hf : ∀ a b c, a * b * c = 1 → f a * f b * f c = 1) :
    ⇑(ofMapMulMulEqOne hf₁ hf) = f :=
  rfl

/-- The preimage of a finite subgroup under an injective group homomorphism is finite. -/
@[to_additive]
lemma Subgroup.finite_comap_of_injective {f : G →* H} (hf : Function.Injective f)
    (S : Subgroup H) [Finite S] : Finite (S.comap f) :=
  .of_injective (fun x ↦ (⟨f x, x.prop⟩ : S)) fun _ _ h ↦
    Subtype.ext <| hf <| congr(Subtype.val $h)

/-- A product of finitely many finite subgroups is finite. -/
@[to_additive]
instance Subgroup.instFinitePi {ι : Type*} [Finite ι] {G : ι → Type*} [(i : ι) → Group (G i)]
    {S : (i : ι) → Subgroup (G i)} [(i : ι) → Finite (S i)] :
    Finite (Subgroup.pi Set.univ S) :=
  .of_injective (fun x i ↦ (⟨x.val i, x.prop i (Set.mem_univ i)⟩ : S i)) fun _ _ h ↦
    Subtype.ext <| funext fun i ↦ congr(Subtype.val ($h i))

/-- The units of a monoid with unique roots have unique roots, as `Units.val` is an injective
homomorphism. -/
@[to_additive AddUnits.instHasUniqueDiv /-- The additive units of an additive monoid with unique
division have unique division, as `AddUnits.val` is an injective homomorphism. -/]
instance Units.instHasUniqueRoots {M : Type*} [Monoid M] [HasUniqueRoots M] :
    HasUniqueRoots Mˣ :=
  Units.val_injective.hasUniqueRoots (Units.coeHom M)

@[to_additive (attr := simp)]
theorem QuotientGroup.range_lift {N : Subgroup G} [N.Normal] {φ : G →* H} (HN : N ≤ φ.ker) :
    (lift N φ HN).range = φ.range :=
  SetLike.coe_injective <| Set.range_quot_lift _

end Group

/-- An element of finite order is trivial if the monoid has no element of prime order. -/
@[to_additive
/-- An element of finite order is zero if the monoid has no element of prime order. -/]
theorem IsOfFinOrder.eq_one_of_forall_prime_pow_eq_one {G : Type*} [Monoid G] {x : G}
    (hx : IsOfFinOrder x) (h : ∀ p : ℕ, p.Prime → ∀ y : G, y ^ p = 1 → y = 1) : x = 1 := by
  by_contra hx1
  obtain ⟨q, hq, hqx⟩ := (orderOf x).exists_prime_and_dvd (mt orderOf_eq_one_iff.mp hx1)
  have hord := orderOf_pow_orderOf_div hx.orderOf_pos.ne' hqx
  have hpow := pow_orderOf_eq_one (x ^ (orderOf x / q))
  rw [hord] at hpow
  rw [h q hq _ hpow, orderOf_one] at hord
  exact hq.one_lt.ne hord

section BigOperators

theorem Finset.exists_eq_one_of_sum_eq_one {ι : Type*} {s : Finset ι} {f : ι → ℤ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (h : ∑ i ∈ s, f i = 1) :
    ∃ i ∈ s, f i = 1 ∧ ∀ j ∈ s, j ≠ i → f j = 0 := by
  obtain ⟨i, hi, hfi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h ▸ one_ne_zero)
  refine ⟨i, hi, by lia [Finset.single_le_sum hf hi, hf i hi], fun j hj hji ↦ ?_⟩
  lia [Finset.add_le_sum hf hi hj hji.symm, hf j hj, hf i hi]

end BigOperators

section MulEquivClass

variable {F M N : Type*} [Monoid M] [Monoid N] [EquivLike F M N] [MulEquivClass F M N] (f : F)
  {x : M}

lemma MulEquiv.squarefree_iff : Squarefree (f x) ↔ Squarefree x := by
  simp [Squarefree, (EquivLike.surjective f).forall, ← map_mul, map_dvd_iff]

/-- Squarefreeness is preserved by multiplicative equivalences. -/
alias ⟨_, Squarefree.map⟩ := MulEquiv.squarefree_iff

end MulEquivClass

section Cubic

/-- Vieta's formulas for a cubic: if `x ≠ y` are roots of `a X ^ 3 + b X ^ 2 + c X + d` and `z`
is the third root as determined by `b = a * -(x + y + z)`, then the other two coefficients are
`a` times the elementary symmetric functions of `x, y, z`, as in `Cubic.c_eq_three_roots` and
`Cubic.d_eq_three_roots`. -/
theorem vieta_formula_cubic {R : Type*} [CommRing R] [NoZeroDivisors R] {a b c d x y z : R}
    (hx : a * x ^ 3 + b * x ^ 2 + c * x + d = 0) (hy : a * y ^ 3 + b * y ^ 2 + c * y + d = 0)
    (hxy : x ≠ y) (hz : b = a * -(x + y + z)) :
    c = a * (x * y + x * z + y * z) ∧ d = a * -(x * y * z) := by
  have hc : c = a * (x * y + x * z + y * z) := by
    refine eq_of_sub_eq_zero ((mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hxy))
    linear_combination hx - hy - (x ^ 2 - y ^ 2) * hz
  exact ⟨hc, by linear_combination hx - x * hc - x ^ 2 * hz⟩

end Cubic

theorem ringChar_ne_two_of_two_ne_zero {R : Type*} [NonAssocSemiring R] (h : (2 : R) ≠ 0) :
    ringChar R ≠ 2 :=
  fun h' ↦ h <| by simpa [h'] using ringChar.Nat.cast_ringChar (R := R)

section ModPow

/-- Algebraic closedness transfers along a ring isomorphism. This is
`IsAlgClosed.of_ringEquiv` without its restriction of both fields to a common universe
(needed e.g. to transfer `IsAlgClosed ℂ` to a completion of a number field `F : Type*` at a
complex place). -/
lemma IsAlgClosed.of_ringEquiv' {k K : Type*} [Field k] [Field K] [IsAlgClosed k]
    (e : k ≃+* K) : IsAlgClosed K := by
  refine IsAlgClosed.of_exists_root _ fun p _ hpi ↦ ?_
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (p.map (e.symm : K →+* k))
    (by rw [Polynomial.degree_map]; exact (Polynomial.degree_pos_of_irreducible hpi).ne')
  refine ⟨e z, (map_eq_zero_iff (e.symm : K →+* k) e.symm.injective).mp ?_⟩
  rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map,
    show (e.symm : K →+* k) (e z) = z from e.symm_apply_apply z]
  exact hz

namespace Units.ModPow

/-- The map on units modulo `n`-th powers induced by a homomorphism that is surjective on units
is surjective. -/
theorem surjective_map {α β : Type*} [CommMonoid α] [CommMonoid β] {φ : α →* β}
    (hφ : Function.Surjective (Units.map φ)) (n : ℕ) : Function.Surjective (map φ n) :=
  .of_comp (g := ((↑) : αˣ → ModPow α n)) (QuotientGroup.mk_surjective.comp hφ)

theorem injective_map_iff {α β : Type*} [CommMonoid α] [CommMonoid β] {φ : α →* β} {n : ℕ} :
    Function.Injective (map φ n) ↔
      ∀ u : αˣ, (∃ w : βˣ, Units.map φ u = w ^ n) → ∃ v : αˣ, u = v ^ n := by
  simp [map, QuotientGroup.map_injective_iff, IsMemLE.le_iff_mem_imp_mem, eq_comm (b := _ ^ n)]

/-- The map on units modulo `n`-th powers induced by a homomorphism that is surjective on units
is injective when every unit in the kernel is an `n`-th power. -/
theorem injective_map {α β : Type*} [CommMonoid α] [CommMonoid β] {φ : α →* β}
    {n : ℕ} (hφ : Function.Surjective (Units.map φ))
    (h : ∀ u : αˣ, Units.map φ u = 1 → ∃ w : αˣ, u = w ^ n) : Function.Injective (map φ n) := by
  refine injective_map_iff.mpr fun u ⟨w, hw⟩ ↦ ?_
  obtain ⟨c, rfl⟩ := hφ w
  obtain ⟨v, hv⟩ := h (u * (c ^ n)⁻¹) (by simp [hw])
  exact ⟨v * c, by rw [mul_pow, ← hv, _root_.inv_mul_cancel_right]⟩

/-- Over an algebraically closed field, the group of `n`-th power classes of units is trivial
(for `n ≠ 0`). -/
lemma subsingleton_of_isAlgClosed (K : Type*) [Field K] [IsAlgClosed K] {n : ℕ} (hn : n ≠ 0) :
    Subsingleton (ModPow K n) :=
  subsingleton_of_forall_exists_pow fun u ↦ exists_unit_eq_pow_iff.mpr <|
    (IsAlgClosed.exists_pow_nat_eq (u : K) (Nat.pos_of_ne_zero hn)).imp fun _ ↦ Eq.symm

/-- The group of `n`-th power classes of units of a domain that is integral over an algebraically
closed field is trivial (for `n ≠ 0`) — the algebra map is then bijective, so this extends
`Units.ModPow.subsingleton_of_isAlgClosed`; e.g., it applies to the residue fields `L[X]/(p)` of
an étale algebra over an algebraically closed field. -/
lemma subsingleton_of_isAlgClosed_of_isIntegral (k K : Type*) [Field k] [IsAlgClosed k]
    [CommRing K] [IsDomain K] [Algebra k K] [Algebra.IsIntegral k K] {n : ℕ} (hn : n ≠ 0) :
    Subsingleton (ModPow K n) :=
  have : Subsingleton (ModPow k n) := subsingleton_of_isAlgClosed k hn
  (congr (RingEquiv.ofBijective (algebraMap k K)
    IsAlgClosed.algebraMap_bijective_of_isIntegral).toMulEquiv n).symm.toEquiv.subsingleton

end Units.ModPow

end ModPow

section Ideal

/-- An ideal contraction is nonzero as soon as its further contraction along an injective ring
homomorphism is nonzero. -/
lemma Ideal.comap_ne_bot_of_comap_comap_ne_bot {R S T : Type*} [CommRing R] [CommRing S]
    [CommRing T] {ρ : R →+* S} {φ : S →+* T} (hρ : Function.Injective ρ) {I : Ideal T}
    (h : (I.comap φ).comap ρ ≠ ⊥) : I.comap φ ≠ ⊥ := fun h0 ↦
  h (by rw [h0, ← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot ρ).mp hρ])

end Ideal

section LinearAlgebra

/-- The determinant of a block diagonal matrix with (possibly) non-uniform block sizes is the
product of the determinants of the blocks. Dependent version of `Matrix.det_blockDiagonal`. -/
theorem Matrix.det_blockDiagonal' {ι : Type*} [Fintype ι] [DecidableEq ι] {η : ι → Type*}
    [(i : ι) → Fintype (η i)] [(i : ι) → DecidableEq (η i)] {R : Type*} [CommRing R]
    (M : (i : ι) → Matrix (η i) (η i) R) :
    (Matrix.blockDiagonal' M).det = ∏ i, (M i).det := by
  let : LinearOrder ι := LinearOrder.lift' _ (Fintype.equivFin ι).injective
  have hbt : (blockDiagonal' M).BlockTriangular Sigma.fst := fun _ _ h ↦
    blockDiagonal'_apply_ne _ _ _ h.ne'
  rw [hbt.det_fintype]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [← Matrix.det_reindex_self (Equiv.sigmaSubtype k)]
  congr 1
  ext
  exact blockDiagonal'_apply_eq ..

/-- The determinant of a component-wise endomorphism of a finite product of finite free modules
is the product of the determinants of the components. Dependent version of `LinearMap.det_pi`. -/
theorem LinearMap.det_pi' {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {S : ι → Type*}
    [(i : ι) → AddCommGroup (S i)] [(i : ι) → Module R (S i)]
    [(i : ι) → Module.Free R (S i)] [(i : ι) → Module.Finite R (S i)]
    (f : (i : ι) → S i →ₗ[R] S i) :
    (LinearMap.pi fun i ↦ (f i).comp (LinearMap.proj i)).det = ∏ i, (f i).det := by
  classical
  let b (i : ι) := Module.Free.chooseBasis R (S i)
  rw [← LinearMap.det_toMatrix (Pi.basis b)]
  have h : LinearMap.toMatrix (Pi.basis b) (Pi.basis b)
        (LinearMap.pi fun i ↦ (f i).comp (LinearMap.proj i)) =
      Matrix.blockDiagonal' fun i ↦ LinearMap.toMatrix (b i) (b i) (f i) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    rcases eq_or_ne i₁ j₁ with rfl | hne
    · simp [LinearMap.toMatrix_apply']
    · simp [LinearMap.toMatrix_apply', Matrix.blockDiagonal'_apply_ne _ _ _ hne,
        Pi.single_eq_of_ne hne]
  rw [h, Matrix.det_blockDiagonal']
  simp [LinearMap.det_toMatrix]

/-- `finrank R p` is squeezed: it is at least `Fintype.card ι` by
`LinearIndependent.fintype_card_le_finrank` (for the family viewed in `p`), and at most
`finrank R M`, hence at most `Fintype.card ι`, by `Submodule.finrank_le`. -/
theorem Submodule.finrank_eq_card_of_linearIndependent {R M ι : Type*} [Ring R]
    [StrongRankCondition R] [AddCommGroup M] [Module R M] [Module.Finite R M] [Fintype ι]
    {p : Submodule R M} [Module.Finite R p] {v : ι → M} (hv : LinearIndependent R v)
    (hvp : ∀ i, v i ∈ p) (hM : Module.finrank R M ≤ Fintype.card ι) :
    Module.finrank R p = Fintype.card ι :=
  (p.finrank_le.trans hM).antisymm
    (hv.of_comp p.subtype (v := fun i ↦ (⟨v i, hvp i⟩ : p))).fintype_card_le_finrank

end LinearAlgebra

namespace WithZero

/-- A `k`-th power in `Mᵐ⁰` equal to `exp n` has `(k : M) ∣ n`: taking `WithZero.log` turns
`b ^ k = exp n` into `k • log b = n`. -/
lemma natCast_dvd_of_pow_eq_exp {M : Type*} [Semiring M] {b : Mᵐ⁰} {k : ℕ} {n : M}
    (h : b ^ k = exp n) :
    (k : M) ∣ n :=
  ⟨_, by simpa [nsmul_eq_mul] using congr(log $h).symm⟩

end WithZero

section Valuation

open Polynomial

/-- At an argument `t` with `v t > 1`, the leading term dominates the value of a monic quadratic
with integral coefficients. -/
theorem Valuation.map_sq_add_mul_add_of_one_lt {R Γ₀ : Type*} [Ring R]
    [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation R Γ₀) {t a b : R} (ha : v a ≤ 1)
    (hb : v b ≤ 1) (ht : 1 < v t) :
    v (t ^ 2 + a * t + b) = v t ^ 2 := by
  have hat : v (a * t) < v (t ^ 2) := by
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left' ha).trans_lt (lt_self_pow₀ ht one_lt_two)
  have h2 : v (t ^ 2 + a * t) = v t ^ 2 := by rw [v.map_add_eq_of_lt_left hat, map_pow]
  rw [v.map_add_eq_of_lt_left (h2 ▸ hb.trans_lt (one_lt_pow₀ ht two_ne_zero)), h2]

variable {L Γ : Type*} [CommRing L] [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ)
  {t a b : L}

/-- If a product of two integral elements is a unit, then each factor is a unit. -/
lemma Valuation.eq_one_of_mul_eq_one (ha : v a ≤ 1) (hb : v b ≤ 1) (hab : v (a * b) = 1) :
    v a = 1 := by
  refine le_antisymm ha ?_
  calc (1 : Γ) = v a * v b := by rw [← map_mul, hab]
    _ ≤ v a * 1 := by gcongr
    _ = v a := mul_one _

/-- If `p` is monic with coefficients that are integral for the valuation `v` and `1 < v t`,
then the value of `p` at `t` is dominated by the leading term: `v (p.eval t) = v t ^ p.natDegree`.
In particular, `p.eval t ≠ 0`. -/
lemma Valuation.map_eval_eq_of_one_lt {p : L[X]} (hp : p.Monic)
    (hcoeff : ∀ i < p.natDegree, v (p.coeff i) ≤ 1) (ht : 1 < v t) :
    v (p.eval t) = v t ^ p.natDegree := by
  set n := p.natDegree with hn
  have h0 : v t ≠ 0 := (zero_lt_one.trans ht).ne'
  have heval : p.eval t = (∑ i ∈ Finset.range n, p.coeff i * t ^ i) + t ^ n := by
    rw [eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul]
  have hlt : v (∑ i ∈ Finset.range n, p.coeff i * t ^ i) < v (t ^ n) := by
    rw [map_pow]
    refine v.map_sum_lt (pow_ne_zero n h0) fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    calc v (p.coeff i * t ^ i) ≤ 1 * v t ^ i := by
          rw [map_mul, map_pow]; gcongr; exact hcoeff i hi
      _ = v t ^ i := one_mul _
      _ < v t ^ n := pow_lt_pow_right₀ ht hi
  rw [heval, v.map_add_eq_of_lt_right hlt, map_pow]

/-- A root of a monic polynomial of positive degree with coefficients that are integral for the
valuation `v` is itself integral. (This is a concrete form of the fact that valuation rings are
integrally closed.) -/
lemma Valuation.le_one_of_root_monic {p : L[X]} (hp : p.Monic)
    (hcoeff : ∀ i < p.natDegree, v (p.coeff i) ≤ 1) (hdeg : p.natDegree ≠ 0)
    (heq : p.eval t = 0) :
    v t ≤ 1 := by
  by_contra! hlt
  have h := v.map_eval_eq_of_one_lt hp hcoeff hlt
  rw [heq, map_zero] at h
  exact (zero_lt_one.trans hlt).ne' (pow_eq_zero_iff hdeg |>.mp h.symm)

end Valuation

section DedekindDomain

open IsDedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- A nonzero element of the fraction field of a Dedekind domain has trivial valuation at all
but finitely many primes. -/
lemma IsDedekindDomain.HeightOneSpectrum.finite_setOf_valuation_ne_one {x : K} (hx : x ≠ 0) :
    {v : HeightOneSpectrum R | v.valuation K x ≠ 1}.Finite := by
  refine ((Support.finite R x).union (Support.finite R x⁻¹)).subset fun v hv ↦ ?_
  rcases lt_or_gt_of_ne hv with h | h
  · refine .inr ?_
    rwa [Support, Set.mem_ofPred_eq, ← (v.valuation K).val_lt_one_iff hx]
  · exact .inl h

lemma Set.integer_mono {S T : Set (HeightOneSpectrum R)} (hST : S ⊆ T) :
    S.integer K ≤ T.integer K :=
  fun _ hx v hv ↦ hx v fun hvS ↦ hv (hST hvS)

lemma Set.unit_mono {S T : Set (HeightOneSpectrum R)} (hST : S ⊆ T) : S.unit K ≤ T.unit K :=
  fun _ hx v hv ↦ hx v fun hvS ↦ hv (hST hvS)

/-- Ideal-level divisibility characterization of `Associates.count`: the multiplicity of `v` in
`J` is at least `k` iff `v ^ k` divides `J`. -/
lemma IsDedekindDomain.HeightOneSpectrum.le_count_iff_le {A : Type*} [CommRing A]
    [IsDedekindDomain A] (v : HeightOneSpectrum A) {J : Ideal A} (hJ : J ≠ ⊥) (k : ℕ) :
    k ≤ (Associates.mk v.asIdeal).count (Associates.mk J).factors ↔ J ≤ v.asIdeal ^ k := by
  rw [← Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr hJ) v.associates_irreducible,
    ← Associates.mk_pow, Associates.mk_le_mk_iff_dvd, Ideal.dvd_iff_le]

/-- The `Multiplicative ℤ`-valued valuation of a unit is determined by the `ℤᵐ⁰`-valued one. -/
lemma IsDedekindDomain.HeightOneSpectrum.valuationOfNeZero_eq_iff (v : HeightOneSpectrum R)
    {u : Kˣ} {m : Multiplicative ℤ} :
    v.valuationOfNeZero u = m ↔ v.valuation K (u : K) = (m : WithZero (Multiplicative ℤ)) := by
  rw [← WithZero.coe_inj, valuationOfNeZero_eq]

lemma IsDedekindDomain.HeightOneSpectrum.toAdd_valuationOfNeZero_eq_log (v : HeightOneSpectrum R)
    (u : Kˣ) :
    Multiplicative.toAdd (v.valuationOfNeZero u) = WithZero.log (v.valuation K (u : K)) := by
  rw [← valuationOfNeZero_eq]
  rfl

variable (K) in
lemma IsDedekindDomain.HeightOneSpectrum.valuationOfNeZero_surjective (v : HeightOneSpectrum R) :
    Function.Surjective (v.valuationOfNeZero (K := K)) := by
  intro m
  obtain ⟨x, hx⟩ := v.valuation_surjective K m
  refine ⟨Units.mk0 x fun h ↦ ?_, by rwa [valuationOfNeZero_eq_iff]⟩
  simp [h] at hx

/-- If the valuation of a unit `u` is the `n`-th power of the valuation of a unit `z`, then the
`v`-adic order of `u` is divisible by `n`. -/
lemma IsDedekindDomain.HeightOneSpectrum.dvd_toAdd_valuationOfNeZero (v : HeightOneSpectrum R)
    {n : ℕ} {u z : Kˣ} (h : v.valuation K (u : K) = v.valuation K (z : K) ^ n) :
    (n : ℤ) ∣ Multiplicative.toAdd (v.valuationOfNeZero u) := by
  have hu : v.valuationOfNeZero u = v.valuationOfNeZero z ^ n := by
    rw [valuationOfNeZero_eq_iff]
    push_cast
    rw [valuationOfNeZero_eq, h]
  exact ⟨Multiplicative.toAdd (v.valuationOfNeZero z), by rw [hu]; simp [toAdd_pow]⟩

/-- The image of the class of a unit `u` under the `v`-adic valuation mod `n` is the class in
`ZMod n` of the `v`-adic order of `u`. This is the computation rule that
`Mathlib.RingTheory.DedekindDomain.SelmerGroup` lacks; it holds by definition, but the
`Multiplicative`/`Additive` defeq abuse in `IsDedekindDomain.HeightOneSpectrum.valuationOfNeZeroMod`
blocks unfolding it by hand. -/
@[simp]
lemma IsDedekindDomain.HeightOneSpectrum.valuationOfNeZeroMod_mk (v : HeightOneSpectrum R)
    (n : ℕ) (u : Kˣ) :
    v.valuationOfNeZeroMod n (u : Units.ModPow K n) =
      Multiplicative.ofAdd ((Multiplicative.toAdd (v.valuationOfNeZero u) : ℤ) : ZMod n) :=
  rfl

/-- The class of a unit `u` in `Units.ModPow K n` has trivial image under the `v`-adic valuation
mod `n` exactly when the `v`-adic valuation of `u` is divisible by `n`. -/
lemma IsDedekindDomain.HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff
    (v : HeightOneSpectrum R) {n : ℕ} {u : Kˣ} :
    v.valuationOfNeZeroMod n (u : Units.ModPow K n) = 1 ↔
      (n : ℤ) ∣ Multiplicative.toAdd (v.valuationOfNeZero u) := by
  rw [valuationOfNeZeroMod_mk, ofAdd_eq_one, ZMod.intCast_zmod_eq_zero_iff_dvd]

lemma IsDedekindDomain.mk_mem_selmerGroup_iff {S : Set (HeightOneSpectrum R)} {n : ℕ} {u : Kˣ} :
    (u : Units.ModPow K n) ∈ selmerGroup (K := K) (S := S) (n := n) ↔
      ∀ v ∉ S, (n : ℤ) ∣ Multiplicative.toAdd (v.valuationOfNeZero u) :=
  forall₂_congr fun v _ ↦ v.valuationOfNeZeroMod_mk_eq_one_iff

/-- If a power of the prime `v` is generated by `π`, then `π` is a `w`-adic unit at every prime
`w ≠ v`. -/
lemma IsDedekindDomain.HeightOneSpectrum.valuation_algebraMap_eq_one_of_pow_eq_span
    {v w : HeightOneSpectrum R} (hne : w ≠ v) {n : ℕ} {π : R}
    (h : v.asIdeal ^ n = Ideal.span {π}) :
    w.valuation K (algebraMap R K π) = 1 := by
  refine w.valuation_eq_one_iff_notMem.mpr fun hmem ↦ hne (HeightOneSpectrum.ext ?_).symm
  refine v.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.IsPrime.le_of_pow_le (n := n) ?_)
  rwa [h, Ideal.span_le, Set.singleton_subset_iff]

open WithZero in
/-- The valuation of an element of `R` not lying in `v ^ 2` is at least `exp (-1)`: it can
vanish at `v` at most to first order. -/
lemma IsDedekindDomain.HeightOneSpectrum.exp_neg_one_le_valuation_algebraMap
    (v : HeightOneSpectrum R) {r : R} (hr : r ∉ v.asIdeal ^ 2) :
    exp (-1 : ℤ) ≤ v.valuation K (algebraMap R K r) := by
  rw [valuation_of_algebraMap]
  have h2 : ¬ v.intValuation r ≤ exp (-((2 : ℕ) : ℤ)) := fun hc ↦
    hr ((intValuation_le_pow_iff_mem v r 2).mp hc)
  rw [intValuation_le_exp_iff_le_emultiplicity, not_le] at h2
  rw [← Nat.cast_one (R := ℤ), exp_le_intValuation_iff_emultiplicity_le]
  exact Order.le_of_lt_succ (mod_cast h2)

/-- In a principal ideal domain, a squarefree element lies in no square of a maximal ideal. -/
lemma IsDedekindDomain.HeightOneSpectrum.notMem_pow_two_of_squarefree
    {R : Type*} [CommRing R] [IsPrincipalIdealRing R] (v : HeightOneSpectrum R) {r : R}
    (hr : Squarefree r) : r ∉ v.asIdeal ^ 2 := by
  obtain ⟨p, hp⟩ := IsPrincipalIdealRing.principal v.asIdeal
  intro hmem
  rw [hp, Ideal.submodule_span_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
  have hunit : IsUnit p := hr p (by rwa [← sq])
  exact v.isPrime.ne_top <| by
    rw [hp, Ideal.submodule_span_eq, Ideal.span_singleton_eq_top]
    exact hunit

namespace IsDiscreteValuationRing

variable (A : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]

@[simp]
lemma asIdeal_maximalIdeal : (maximalIdeal A).asIdeal = IsLocalRing.maximalIdeal A := rfl

variable {A}

/-- The maximal ideal is the only height-one prime of a discrete valuation ring. -/
lemma _root_.IsDedekindDomain.HeightOneSpectrum.eq_maximalIdeal (P : HeightOneSpectrum A) :
    P = maximalIdeal A :=
  HeightOneSpectrum.ext (IsLocalRing.eq_maximalIdeal P.isMaximal)

theorem exists_unitsMap_eq_of_valuationOfNeZero_eq_one {L : Type*} [Field L] [Algebra A L]
    [IsFractionRing A L] {x : Lˣ} (hx : (maximalIdeal A).valuationOfNeZero x = 1) :
    ∃ b : Aˣ, Units.map (algebraMap A L : A →* L) b = x := by
  have hmem : (x : L) ∈ MonoidHom.mker ((maximalIdeal A).valuation L) := by
    rw [MonoidHom.mem_mker, ← HeightOneSpectrum.valuationOfNeZero_eq, hx, WithZero.coe_one]
  rw [mker_valuation_eq_isUnitSubmonoid] at hmem
  obtain ⟨b, hb, hbx⟩ := hmem
  exact ⟨hb.unit, Units.ext hbx⟩

end IsDiscreteValuationRing

namespace IsDedekindDomain.HeightOneSpectrum

variable {B C : Type*} [CommRing B] [CommRing C]

/-- The height-one prime of `B` obtained by contracting a height-one prime along a ring
homomorphism `ψ : B →+* C`, given that the contraction is nonzero. -/
def comapOfNeBot (ψ : B →+* C) (w : HeightOneSpectrum C) (hne : w.asIdeal.comap ψ ≠ ⊥) :
    HeightOneSpectrum B where
  asIdeal := w.asIdeal.comap ψ
  isPrime := w.isPrime.comap ψ
  ne_bot := hne

@[simp]
lemma comapOfNeBot_asIdeal (ψ : B →+* C) (w : HeightOneSpectrum C)
    (hne : w.asIdeal.comap ψ ≠ ⊥) :
    (comapOfNeBot ψ w hne).asIdeal = w.asIdeal.comap ψ :=
  rfl

variable [IsDedekindDomain B] [IsDedekindDomain C] {L N : Type*} [Field L] [Algebra B L]
  [IsFractionRing B L] [Field N] [Algebra C N] [IsFractionRing C N]

/-- The `w`-adic valuation of `φ u` is the valuation of `u` at the contracted prime, raised
to a fixed positive power (the ramification index), for an embedding `φ` of fraction fields
compatible with an embedding `ψ` of Dedekind domains. -/
theorem exists_valuationOfNeZero_map_eq (φ : L →+* N) (ψ : B →+* C)
    (hcomp : (algebraMap C N).comp ψ = φ.comp (algebraMap B L))
    (w : HeightOneSpectrum C) (hne : w.asIdeal.comap ψ ≠ ⊥) :
    ∃ e : ℕ, ∀ u : Lˣ, w.valuationOfNeZero (Units.map (φ : L →* N) u) =
      (comapOfNeBot ψ w hne).valuationOfNeZero u ^ e := by
  let : Algebra B C := ψ.toAlgebra
  let : Algebra L N := φ.toAlgebra
  let : Algebra B N := (φ.comp (algebraMap B L)).toAlgebra
  have hψ : Function.Injective ψ := by
    have h : Function.Injective ((algebraMap C N).comp ψ) := by
      rw [hcomp]
      exact φ.injective.comp (IsFractionRing.injective B L)
    exact fun x y hxy ↦ h (by simp only [RingHom.comp_apply, hxy])
  have : IsScalarTower B L N := .of_algebraMap_eq' rfl
  have : IsScalarTower B C N := .of_algebraMap_eq fun x ↦ (RingHom.congr_fun hcomp x).symm
  have : Module.IsTorsionFree B C := Module.isTorsionFree_iff_algebraMap_injective.mpr hψ
  have : w.asIdeal.LiesOver (comapOfNeBot ψ w hne).asIdeal := ⟨rfl⟩
  refine ⟨w.asIdeal.ramificationIdx B, fun u ↦ ?_⟩
  rw [valuationOfNeZero_eq_iff, WithZero.coe_pow, valuationOfNeZero_eq, Units.coe_map,
    MonoidHom.coe_ofClass]
  exact (valuation_liesOver N (comapOfNeBot ψ w hne) w (u : L)).symm

/-- Divisibility of adic valuations transports along compatible embeddings: if the valuation
of `u` at the contracted prime is divisible by `n`, so is the `w`-adic valuation of `φ u`. -/
theorem dvd_toAdd_valuationOfNeZero_map (φ : L →+* N) (ψ : B →+* C)
    (hcomp : (algebraMap C N).comp ψ = φ.comp (algebraMap B L))
    (w : HeightOneSpectrum C) (hne : w.asIdeal.comap ψ ≠ ⊥) {n : ℕ} (u : Lˣ)
    (h : (n : ℤ) ∣ Multiplicative.toAdd ((comapOfNeBot ψ w hne).valuationOfNeZero u)) :
    (n : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero (Units.map (φ : L →* N) u)) := by
  obtain ⟨e, he⟩ := exists_valuationOfNeZero_map_eq φ ψ hcomp w hne
  rw [he u, toAdd_pow, nsmul_eq_mul]
  exact h.mul_left _

/-- The maximal ideal of the ring of integers of the completion of `K` at `v` contracts
to `v` itself. -/
theorem comap_maximalIdeal_adicCompletionIntegers (v : HeightOneSpectrum R) :
    (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)).comap
      (algebraMap R (v.adicCompletionIntegers K)) = v.asIdeal := by
  ext x
  rw [Ideal.mem_comap, ← valuation_lt_one_iff_mem (K := K)]
  refine (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (v.adicCompletion K)
    (WithZero (Multiplicative ℤ))))).trans ?_
  rw [show ((algebraMap R (v.adicCompletionIntegers K) x : v.adicCompletionIntegers K) :
    v.adicCompletion K) = ((algebraMap R K x : K) : v.adicCompletion K) from rfl,
    valuedAdicCompletion_eq_valuation']

end IsDedekindDomain.HeightOneSpectrum

end DedekindDomain

section PrimesAbove

open IsDedekindDomain

variable (R : Type*) [CommRing R] (B : Type*) [CommRing B] [Algebra R B]

/-- The primes of `B` lying above a set `S` of primes of `R`. -/
def IsDedekindDomain.HeightOneSpectrum.primesAbove (S : Set (HeightOneSpectrum R)) :
    Set (HeightOneSpectrum B) :=
  {w | ∃ v ∈ S, v.asIdeal = w.asIdeal.under R}

lemma IsDedekindDomain.HeightOneSpectrum.primesAbove_mono {S T : Set (HeightOneSpectrum R)}
    (hST : S ⊆ T) : primesAbove R B S ⊆ primesAbove R B T :=
  fun _ ⟨v, hv, hva⟩ ↦ ⟨v, hST hv, hva⟩

@[simp]
lemma IsDedekindDomain.HeightOneSpectrum.primesAbove_empty :
    primesAbove R B (∅ : Set (HeightOneSpectrum R)) = ∅ := by
  ext w
  simp [primesAbove]

section

variable [IsDedekindDomain R] [IsDedekindDomain B] [Algebra.IsIntegral R B]

instance IsDedekindDomain.HeightOneSpectrum.instLiesOverUnder (w : HeightOneSpectrum B) :
    w.asIdeal.LiesOver (w.under R).asIdeal :=
  Ideal.over_under ..

lemma IsDedekindDomain.HeightOneSpectrum.mem_primesAbove_iff (S : Set (HeightOneSpectrum R))
    (w : HeightOneSpectrum B) :
    w ∈ primesAbove R B S ↔ w.under R ∈ S := by
  refine ⟨fun ⟨v, hv, hva⟩ ↦ ?_, fun hw ↦ ⟨w.under R, hw, rfl⟩⟩
  rwa [show w.under R = v from HeightOneSpectrum.ext hva.symm]

/-- Only finitely many primes of `B` lie above a finite set of primes of `R`: each fiber
injects into `Ideal.primesOver`, which is finite for a Dedekind extension. -/
lemma IsDedekindDomain.HeightOneSpectrum.primesAbove_finite [Module.IsTorsionFree R B]
    {S : Set (HeightOneSpectrum R)} (hS : S.Finite) :
    (primesAbove R B S).Finite := by
  have hsub : primesAbove R B S ⊆
      ⋃ v ∈ S, {w : HeightOneSpectrum B | w.asIdeal ∈ v.asIdeal.primesOver B} :=
    fun w ⟨v, hv, hva⟩ ↦ Set.mem_biUnion hv ⟨w.isPrime, ⟨hva⟩⟩
  refine (hS.biUnion fun v _ ↦ ?_).subset hsub
  have := v.isMaximal
  exact (IsDedekindDomain.primesOver_finite v.asIdeal B).preimage
    (fun a _ b _ hab ↦ HeightOneSpectrum.ext hab)

end

variable [IsDedekindDomain B]

/-- The `S`-Selmer group of `L`, where `B` is a Dedekind domain with fraction field `L` and `S`
is a set of primes of `R`: the classes of `Lˣ` modulo `n`-th powers whose valuation is divisible
by `n` at every prime of `B` not lying above `S`. -/
def IsDedekindDomain.selmerGroupAbove (L : Type*) [Field L] [Algebra B L] [IsFractionRing B L]
    (S : Set (HeightOneSpectrum R)) (n : ℕ) : Subgroup (Units.ModPow L n) :=
  selmerGroup (R := B) (K := L) (S := HeightOneSpectrum.primesAbove R B S) (n := n)

lemma IsDedekindDomain.mem_selmerGroupAbove_iff (L : Type*) [Field L] [Algebra B L]
    [IsFractionRing B L] (S : Set (HeightOneSpectrum R)) (n : ℕ) (x : Units.ModPow L n) :
    x ∈ selmerGroupAbove R B L S n ↔
      ∀ w ∉ HeightOneSpectrum.primesAbove R B S, w.valuationOfNeZeroMod n x = 1 :=
  Iff.rfl

lemma IsDedekindDomain.selmerGroupAbove_empty (L : Type*) [Field L] [Algebra B L]
    [IsFractionRing B L] (n : ℕ) :
    selmerGroupAbove R B L (∅ : Set (HeightOneSpectrum R)) n =
      selmerGroup (R := B) (K := L) (S := (∅ : Set (HeightOneSpectrum B))) (n := n) := by
  rw [selmerGroupAbove, HeightOneSpectrum.primesAbove_empty]

end PrimesAbove

end

/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

public import Mathlib
public import EllipticCurves.Mathlib.Henselian
public import EllipticCurves.Mathlib.AdicCompletionExtension
public import EllipticCurves.Mathlib.SelmerGroup

/-!
# Square classes of units over a local field

Let `K` be the fraction field of a Dedekind domain, `v` a height-one prime with finite
residue field, and `K_v` the completion (of characteristic `0`). This file proves the
multiplicative (`𝔾ₘ`) input to the 2-descent machinery, together with the general Henselian
square-class lemmas it rests on (Mathlib-upstreaming candidates).

* `IsDedekindDomain.HeightOneSpectrum.card_selmerGroup_integralClosure`: for odd residue
  characteristic and a finite separable extension `L` of `K_v` with `B` the integral
  closure of `𝒪_v` in `L`, the Selmer group `L(∅, 2)` (classes of units of `L` with even
  valuation at every prime of `B`) has exactly two elements.

  This is the multiplicative (`𝔾ₘ`) analogue of the additive structure theorem
  `WeierstrassCurve.Affine.exists_finiteIndex_addSubgroup_equiv_adicCompletionIntegers` (in
  `EllipticCurves.WeierstrassFormalGroup`, fed by the integral model of
  `EllipticCurves.IntegralModel`). It is proved here: `𝒪_v` is a complete discrete valuation
  ring, hence Henselian (`henselianLocalRing_adicCompletionIntegers`), so by the theory of
  finite algebras over Henselian local rings (see `EllipticCurves.Mathlib.Henselian`, vendored
  from the FLT project) its integral closure `B` in `L` is a Henselian discrete valuation ring
  with finite residue field `k`. Then `L(∅, 2) ≅ Bˣ/(Bˣ)²` (`selmerGroup.fromUnitLift` is
  bijective over a DVR), the principal units of `B` are squares by Hensel's lemma applied to
  `X² - u` (`IsSquare.of_sub_one_mem_maximalIdeal`), so `Bˣ/(Bˣ)² ≅ kˣ/(kˣ)²`, which has order
  `2` for a finite field of odd characteristic.

* `IsDedekindDomain.HeightOneSpectrum.valued_norm_eq_pow_inertiaDeg`: for nonzero `z` in a
  finite separable extension `L` of `K_v` (with `K` of characteristic `0`),
  `v(N_{L/K_v} z) = w(z) ^ f`, where `w` is the height-one prime of the integral closure of
  `𝒪_v` in `L` and `f` its inertia degree over `v`.
-/

@[expose] public section

open IsDedekindDomain Polynomial WithZero

/-!
### General lemmas: characteristic `2`, units modulo `n`-th powers
-/

theorem ringChar_ne_two_of_two_ne_zero {R : Type*} [NonAssocRing R] (h : (2 : R) ≠ 0) :
    ringChar R ≠ 2 :=
  fun h' ↦ h <| by simpa [h'] using ringChar.Nat.cast_ringChar (R := R)

namespace Units.ModPow

/-- The map on units modulo `n`-th powers induced by a homomorphism that is surjective on units
is surjective. -/
theorem surjective_map {α β : Type*} [CommMonoid α] [CommMonoid β] {φ : α →* β}
    (hφ : Function.Surjective (Units.map φ)) (n : ℕ) : Function.Surjective (map φ n) :=
  .of_comp (g := ((↑) : αˣ → ModPow α n)) (QuotientGroup.mk_surjective.comp hφ)

theorem injective_map_iff {α β : Type*} [CommMonoid α] [CommMonoid β] {φ : α →* β} {n : ℕ} :
    Function.Injective (map φ n) ↔
      ∀ u : αˣ, (∃ w : βˣ, Units.map φ u = w ^ n) → ∃ v : αˣ, u = v ^ n := by
  simp [map, QuotientGroup.map_injective_iff, IsMemLE.le_iff_mem_imp_mem, eq_comm]

/-- The map on units modulo `n`-th powers induced by a homomorphism that is surjective on units
is injective when every unit in the kernel is an `n`-th power. -/
theorem injective_map {α β : Type*} [CommMonoid α] [CommMonoid β] {φ : α →* β}
    {n : ℕ} (hφ : Function.Surjective (Units.map φ))
    (h : ∀ u : αˣ, Units.map φ u = 1 → ∃ w : αˣ, u = w ^ n) : Function.Injective (map φ n) := by
  refine injective_map_iff.mpr fun u ⟨w, hw⟩ ↦ ?_
  obtain ⟨c, rfl⟩ := hφ w
  obtain ⟨v, hv⟩ := h (u * (c ^ n)⁻¹) (by simp [hw])
  exact ⟨v * c, by rw [mul_pow, ← hv, _root_.inv_mul_cancel_right]⟩

end Units.ModPow

/-!
### Square classes of units of a Henselian local ring

The lemmas in this section are stated in their natural generality: Henselian local rings in
which `2` is a unit, and finite fields of odd characteristic. They are Mathlib-upstreaming
candidates.
-/

section Henselian

open IsLocalRing

/-- In a Henselian local ring in which `2` is a unit, every element congruent to `1` modulo
the maximal ideal is a square (Hensel's lemma for `X ^ 2 - u`). -/
theorem IsSquare.of_sub_one_mem_maximalIdeal {A : Type*} [CommRing A] [HenselianLocalRing A]
    (h2 : IsUnit (2 : A)) {u : A} (hu : u - 1 ∈ maximalIdeal A) : IsSquare u := by
  obtain ⟨a, ha, -⟩ := HenselianLocalRing.is_henselian (X ^ 2 - C u)
    (monic_X_pow_sub_C u two_ne_zero) 1 (by simpa using neg_mem hu)
    (by simpa [one_add_one_eq_two] using h2)
  have h : a ^ 2 = u := by simpa [IsRoot, sub_eq_zero] using ha
  exact ⟨a, by rw [← h, pow_two]⟩

/-- In a Henselian local ring in which `2` is a unit, every unit whose residue is `1` is the
square of a unit. -/
theorem IsLocalRing.exists_eq_sq_of_residue_eq_one {A : Type*} [CommRing A]
    [HenselianLocalRing A] (h2 : IsUnit (2 : A)) {u : Aˣ} (hu : residue A u = 1) :
    ∃ w : Aˣ, u = w ^ 2 := by
  refine exists_unit_eq_pow_iff.mpr <| (isSquare_iff_exists_sq _).mp <|
    IsSquare.of_sub_one_mem_maximalIdeal h2 ?_
  rwa [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero]

/-- The group of square classes of a finite field of odd characteristic has order `2`. -/
theorem Nat.card_units_quotient_squares {k : Type*} [Field k] [Finite k]
    (h2 : ringChar k ≠ 2) :
    Nat.card (kˣ ⧸ (powMonoidHom 2 : kˣ →* kˣ).range) = 2 := by
  have : Fintype k := Fintype.ofFinite k
  have hodd : Fintype.card k % 2 = 1 := FiniteField.odd_card_of_char_ne_two h2
  rw [← Subgroup.index, IsCyclic.index_powMonoidHom_range, Nat.card_units,
    Nat.card_eq_fintype_card,
    Nat.gcd_eq_right (by have := Fintype.card_pos (α := k); lia)]

/-- The group of square classes of the units of a Henselian local ring with finite residue
field in which `2` is a unit has order `2`: reduction to the residue field is a bijection on
square classes, since the principal units are squares by Hensel's lemma. -/
theorem Nat.card_units_quotient_squares_of_henselian {A : Type*} [CommRing A]
    [HenselianLocalRing A] [Finite (ResidueField A)] (h2 : IsUnit (2 : A)) :
    Nat.card (Aˣ ⧸ (powMonoidHom 2 : Aˣ →* Aˣ).range) = 2 := by
  have hφ := surjective_units_map_of_local_ringHom _ (residue_surjective (R := A)) inferInstance
  have h2' : ringChar (ResidueField A) ≠ 2 :=
    ringChar_ne_two_of_two_ne_zero <| map_ofNat (residue A) 2 ▸ (h2.map (residue A)).ne_zero
  have hinj := Units.ModPow.injective_map hφ fun _ hu ↦
    exists_eq_sq_of_residue_eq_one h2 congr(Units.val $hu)
  exact (Nat.card_congr (.ofBijective _ ⟨hinj, Units.ModPow.surjective_map hφ 2⟩)).trans
    (Nat.card_units_quotient_squares h2')

end Henselian

/-!
### Units of a discrete valuation ring and the Selmer group `L(∅, n)`
-/

theorem IsDedekindDomain.HeightOneSpectrum.valuationOfNeZero_surjective {R : Type*}
    [CommRing R] [IsDedekindDomain R] (v : HeightOneSpectrum R) (K : Type*) [Field K]
    [Algebra R K] [IsFractionRing R K] : Function.Surjective (v.valuationOfNeZero (K := K)) := by
  intro m
  obtain ⟨x, hx⟩ := v.valuation_surjective K m
  refine ⟨Units.mk0 x fun h ↦ ?_, by rwa [valuationOfNeZero_eq_iff]⟩
  simp [h] at hx

theorem IsDiscreteValuationRing.exists_unitsMap_eq_of_valuationOfNeZero_eq_one {A : Type*}
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] {L : Type*} [Field L] [Algebra A L]
    [IsFractionRing A L] {x : Lˣ} (hx : (maximalIdeal A).valuationOfNeZero x = 1) :
    ∃ b : Aˣ, Units.map (algebraMap A L : A →* L) b = x := by
  have hmem : (x : L) ∈ MonoidHom.mker ((maximalIdeal A).valuation L) := by
    rw [MonoidHom.mem_mker, ← HeightOneSpectrum.valuationOfNeZero_eq, hx, WithZero.coe_one]
  rw [mker_valuation_eq_isUnitSubmonoid] at hmem
  obtain ⟨b, hb, hbx⟩ := hmem
  exact ⟨hb.unit, Units.ext hbx⟩

@[simp] lemma IsDedekindDomain.selmerGroup.coe_fromUnitLift_mk {R : Type*} [CommRing R]
    [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] {n : ℕ}
    [Fact (0 < n)] (u : Rˣ) :
    (fromUnitLift (K := K) (u : Units.ModPow R n) : Units.ModPow K n) =
      Units.map (algebraMap R K : R →* K) u :=
  rfl

/-- Over a discrete valuation ring, every class in `L(∅, n)` comes from a unit: a representative
of valuation `n * k`, divided by the `n`-th power of an element of valuation `k`, is a unit.
Together with Mathlib's `IsDedekindDomain.selmerGroup.fromUnitLift_injective`, this makes
`IsDedekindDomain.selmerGroup.fromUnitLift` bijective. -/
theorem IsDedekindDomain.selmerGroup.fromUnitLift_surjective {B : Type*} [CommRing B]
    [IsDomain B] [IsDiscreteValuationRing B] {L : Type*} [Field L] [Algebra B L]
    [IsFractionRing B L] {n : ℕ} [Fact (0 < n)] :
    Function.Surjective (@fromUnitLift B _ _ L _ _ _ n _) := by
  intro x
  obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective x.val
  obtain ⟨k, hk⟩ : (n : ℤ) ∣
      Multiplicative.toAdd ((IsDiscreteValuationRing.maximalIdeal B).valuationOfNeZero u) := by
    rw [← HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff, hu]
    exact x.prop (IsDiscreteValuationRing.maximalIdeal B) (Set.notMem_empty _)
  obtain ⟨w, hw⟩ :=
    (IsDiscreteValuationRing.maximalIdeal B).valuationOfNeZero_surjective L (.ofAdd k)
  obtain ⟨b, hb⟩ := IsDiscreteValuationRing.exists_unitsMap_eq_of_valuationOfNeZero_eq_one (A := B)
    (x := u * (w ^ n)⁻¹) (Multiplicative.toAdd.injective (by simp [hk, hw]))
  refine ⟨QuotientGroup.mk b, Subtype.ext ?_⟩
  rw [coe_fromUnitLift_mk, hb, ← hu, Units.ModPow.mk_eq_mk_iff]
  exact ⟨w⁻¹, by rw [inv_pow]⟩

/-!
### The integral closure of `𝒪_v` in a finite separable extension of `K_v`

Since `𝒪_v` is Henselian, its integral closure `B` in a finite separable extension `L` of
`K_v` is a Henselian discrete valuation ring with finite residue field. The lemmas below
record this; the section proves the norm-valuation compatibility
`valued_norm_eq_pow_inertiaDeg` and culminates in the count `#L(∅, 2) = 2`.
-/

namespace IsDedekindDomain.HeightOneSpectrum

open IsLocalRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  (v : HeightOneSpectrum R)
  (L : Type*) [Field L] [Algebra (v.adicCompletionIntegers K) L]

/-- If the residue characteristic of `v` is odd, then `2` is a unit in the integral closure
of `𝒪_v` in `L`. -/
theorem isUnit_two_integralClosure (hv2 : (2 : R) ∉ v.asIdeal) :
    IsUnit (2 : integralClosure (v.adicCompletionIntegers K) L) := by
  have h : IsUnit (2 : v.adicCompletionIntegers K) := by
    rw [← IsLocalRing.notMem_maximalIdeal]
    intro hmem
    rw [show (2 : v.adicCompletionIntegers K) = algebraMap R (v.adicCompletionIntegers K) 2
        from (map_ofNat _ 2).symm, ← Ideal.mem_comap,
      v.comap_maximalIdeal_adicCompletionIntegers] at hmem
    exact hv2 hmem
  have := h.map (algebraMap (v.adicCompletionIntegers K)
    (integralClosure (v.adicCompletionIntegers K) L))
  rwa [map_ofNat] at this

variable [Algebra (v.adicCompletion K) L]
  [IsScalarTower (v.adicCompletionIntegers K) (v.adicCompletion K) L]
  [FiniteDimensional (v.adicCompletion K) L]
  [Algebra.IsSeparable (v.adicCompletion K) L]

/-- The integral closure of `𝒪_v` in a finite separable extension of `K_v` is a finite
`𝒪_v`-module. -/
instance module_finite_integralClosure :
    Module.Finite (v.adicCompletionIntegers K)
      (integralClosure (v.adicCompletionIntegers K) L) :=
  IsIntegralClosure.finite (v.adicCompletionIntegers K) (v.adicCompletion K) L _

/-- The integral closure of `𝒪_v` in a finite separable extension of `K_v` is torsion-free
over `𝒪_v`, as `𝒪_v` embeds into it. -/
instance isTorsionFree_integralClosure :
    Module.IsTorsionFree (v.adicCompletionIntegers K)
      (integralClosure (v.adicCompletionIntegers K) L) := by
  rw [Module.isTorsionFree_iff_algebraMap_injective]
  have hinj : Function.Injective (algebraMap (v.adicCompletionIntegers K) L) := by
    rw [IsScalarTower.algebraMap_eq (v.adicCompletionIntegers K) (v.adicCompletion K) L]
    exact (algebraMap (v.adicCompletion K) L).injective.comp
      (FaithfulSMul.algebraMap_injective _ _)
  exact fun a b hab ↦ hinj (congrArg Subtype.val hab)

/-- The integral closure of `𝒪_v` in a finite separable extension of `K_v` is a local ring:
a finite algebra over the Henselian local ring `𝒪_v` is a product of local rings, and a
domain admits no nontrivial such decomposition. -/
instance isLocalRing_integralClosure :
    IsLocalRing (integralClosure (v.adicCompletionIntegers K) L) := by
  obtain ⟨n, e, he, hloc⟩ :=
    HenselianLocalRing.exists_completeOrthogonalIdempotents_forall_isLocalRing
      (R := v.adicCompletionIntegers K) (A := integralClosure (v.adicCompletionIntegers K) L)
  -- in a domain, one of the idempotents is `1`
  obtain ⟨i, hi⟩ : ∃ i, e i = 1 := by
    by_contra! h
    have h0 i : e i = 0 :=
      (IsIdempotentElem.iff_eq_zero_or_one.mp (he.idem i)).resolve_right (h i)
    have := he.complete
    rw [Finset.sum_eq_zero fun i _ ↦ h0 i] at this
    exact zero_ne_one this
  -- so the corresponding corner is the whole ring
  have hbij : Function.Bijective
      (algebraMap (integralClosure (v.adicCompletionIntegers K) L) (he.idem i).Corner) := by
    refine ⟨?_, (he.idem i).toCorner_surjective⟩
    rw [RingHom.injective_iff_ker_eq_bot, (he.idem i).ker_toCorner, hi, sub_self,
      Ideal.span_singleton_eq_bot]
  exact @RingEquiv.isLocalRing _ _ _ (hloc i) _ (RingEquiv.ofBijective _ hbij).symm

/-- The integral closure of `𝒪_v` in a finite separable extension of `K_v` is Henselian. -/
instance henselianLocalRing_integralClosure :
    HenselianLocalRing (integralClosure (v.adicCompletionIntegers K) L) :=
  .of_finite (R := v.adicCompletionIntegers K)

section

variable [Finite (R ⧸ v.asIdeal)]

/-- The integral closure of `𝒪_v` in a finite separable extension of `K_v` has finite
residue field when the residue field of `v` is finite. -/
instance finite_residueField_integralClosure :
    Finite (ResidueField (integralClosure (v.adicCompletionIntegers K) L)) :=
  IsLocalRing.ResidueField.finite_of_finite (R := v.adicCompletionIntegers K) inferInstance

end

variable [IsDedekindDomain (integralClosure (v.adicCompletionIntegers K) L)]

/-- The integral closure of `𝒪_v` in a finite separable extension of `K_v` is a discrete
valuation ring. -/
instance isDiscreteValuationRing_integralClosure :
    IsDiscreteValuationRing (integralClosure (v.adicCompletionIntegers K) L) := by
  have hinj : Function.Injective (algebraMap (v.adicCompletionIntegers K) L) := by
    rw [IsScalarTower.algebraMap_eq (v.adicCompletionIntegers K) (v.adicCompletion K) L]
    exact (algebraMap (v.adicCompletion K) L).injective.comp
      (FaithfulSMul.algebraMap_injective _ _)
  rw [IsScalarTower.algebraMap_eq (v.adicCompletionIntegers K)
    (integralClosure (v.adicCompletionIntegers K) L) L, RingHom.coe_comp] at hinj
  exact ((IsDiscreteValuationRing.TFAE _ fun h ↦
    IsDiscreteValuationRing.not_isField (v.adicCompletionIntegers K)
      (isField_of_isIntegral_of_isField hinj.of_comp h)).out 1 3).mpr ‹IsDedekindDomain _›

/-- Any nonzero element of a discrete valuation ring generates a power of the maximal ideal,
and its valuation at the unique height-one prime is `exp` of minus that exponent. -/
private lemma exists_intValuation_eq_exp_neg {A : Type*} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] {r : A} (hr : r ≠ 0) :
    ∃ n : ℕ, (IsDiscreteValuationRing.maximalIdeal A).intValuation r = exp (-(n : ℤ)) ∧
      Ideal.span {r} = IsLocalRing.maximalIdeal A ^ n := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr hπ
  have hπ1 : (IsDiscreteValuationRing.maximalIdeal A).intValuation π = exp (-1) :=
    (IsDiscreteValuationRing.maximalIdeal A).intValuation_singleton hπ.ne_zero
      hπ.maximalIdeal_eq
  have hu : (IsDiscreteValuationRing.maximalIdeal A).intValuation u = 1 := by
    simp [IsDiscreteValuationRing.maximalIdeal]
  refine ⟨n, ?_, ?_⟩
  · rw [map_mul, map_pow, hu, hπ1, one_mul, ← exp_nsmul]
    simp
  · rw [Ideal.span_singleton_eq_span_singleton.mpr (associated_unit_mul_left _ _ u.isUnit),
      ← Ideal.span_singleton_pow, hπ.maximalIdeal_eq]

private lemma valued_norm_algebraMap [CharZero K]
    (w : HeightOneSpectrum (integralClosure (v.adicCompletionIntegers K) L))
    {r : integralClosure (v.adicCompletionIntegers K) L} (hr : r ≠ 0) :
    Valued.v (Algebra.norm (v.adicCompletion K)
        (algebraMap (integralClosure (v.adicCompletionIntegers K) L) L r)) =
      w.intValuation r ^ w.asIdeal.inertiaDeg (v.adicCompletionIntegers K) := by
  obtain rfl := w.eq_maximalIdeal
  have : (IsLocalRing.maximalIdeal (integralClosure (v.adicCompletionIntegers K) L)).LiesOver
      (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) :=
    ⟨(IsLocalRing.eq_maximalIdeal inferInstance).symm⟩
  obtain ⟨n, hval, hspan⟩ := exists_intValuation_eq_exp_neg hr
  have hrel : Ideal.span {(Algebra.intNorm (v.adicCompletionIntegers K)
      (integralClosure (v.adicCompletionIntegers K) L) r)} =
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^
        ((IsLocalRing.maximalIdeal (integralClosure (v.adicCompletionIntegers K) L)).inertiaDeg
          (v.adicCompletionIntegers K) * n) := by
    rw [← Ideal.relNorm_singleton, hspan, map_pow,
      Ideal.relNorm_eq_pow_of_isMaximal _ (IsLocalRing.maximalIdeal _), ← pow_mul]
  rw [← Algebra.algebraMap_intNorm (A := v.adicCompletionIntegers K) (L := L),
    valued_of_span_singleton_eq_maximalIdeal_pow v hrel, hval, ← exp_nsmul]
  simp [mul_comm]

variable [IsFractionRing (integralClosure (v.adicCompletionIntegers K) L) L]

/-- **Valuation of the norm** over the completion: for nonzero `z` in a finite separable
extension `L` of `K_v` and `w` the (unique) height-one prime of the integral closure `𝒪_L`
of `𝒪_v` in `L`, `v(N_{L/K_v} z) = w(z) ^ f`, where `f` is the inertia degree of `w`
over `v`. -/
theorem valued_norm_eq_pow_inertiaDeg [CharZero K]
    (w : HeightOneSpectrum (integralClosure (v.adicCompletionIntegers K) L)) {z : L}
    (hz : z ≠ 0) :
    Valued.v (Algebra.norm (v.adicCompletion K) z) =
      w.valuation L z ^ w.asIdeal.inertiaDeg (v.adicCompletionIntegers K) := by
  obtain ⟨r, s, hs, rfl⟩ :=
    IsFractionRing.div_surjective (A := integralClosure (v.adicCompletionIntegers K) L) z
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  have hsL : algebraMap (integralClosure (v.adicCompletionIntegers K) L) L s ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ L)).mpr hs0
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp at hz
  rw [map_div₀ (w.valuation L), valuation_of_algebraMap, valuation_of_algebraMap, div_pow,
    eq_div_iff (pow_ne_zero _ (w.intValuation_ne_zero s hs0)),
    ← valued_norm_algebraMap v L w hr0, ← valued_norm_algebraMap v L w hs0,
    ← map_mul, ← map_mul, div_mul_cancel₀ _ hsL]

variable [Finite (R ⧸ v.asIdeal)]

/-- For a finite separable extension `L` of the completion `K_v` at a place of odd residue
characteristic, the group of square classes of `L` that have even valuation at every prime
of the integral closure `B` of `𝒪_v` has exactly two elements.

This is the multiplicative analogue of
`exists_finiteIndex_addSubgroup_equiv_adicCompletionIntegers`; see the module docstring for
an outline of the proof. -/
theorem card_selmerGroup_integralClosure (hv2 : (2 : R) ∉ v.asIdeal) :
    Nat.card (selmerGroup (R := integralClosure (v.adicCompletionIntegers K) L) (K := L)
      (S := (∅ : Set (HeightOneSpectrum (integralClosure (v.adicCompletionIntegers K) L))))
      (n := 2)) = 2 := by
  have : Fact (0 < 2) := ⟨two_pos⟩
  have hbij : Function.Bijective
      (@_root_.IsDedekindDomain.selmerGroup.fromUnitLift
        (integralClosure (v.adicCompletionIntegers K) L) _ _ L _ _ _ 2 _) :=
    ⟨_root_.IsDedekindDomain.selmerGroup.fromUnitLift_injective,
      _root_.IsDedekindDomain.selmerGroup.fromUnitLift_surjective⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ hbij)]
  exact Nat.card_units_quotient_squares_of_henselian (v.isUnit_two_integralClosure L hv2)

end IsDedekindDomain.HeightOneSpectrum

end

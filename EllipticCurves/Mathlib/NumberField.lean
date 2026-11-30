/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.RingTheory.ClassGroup.Basic

import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.RingTheory.ClassGroup.ExtendedHom

/-!
# Number fields: rings of integers in extensions, discriminants and unit ranks of cubic fields

General-purpose results on number fields, developed for the Mordell-Weil theorem and the rank
example, that look like candidates for Mathlib.

* `NumberField.finite_classGroup_integralClosure` and `NumberField.fg_units_integralClosure`: the
  class number theorem and the finite generation of the unit group for the integral closure of
  `𝓞 K` in a finite extension of a number field `K`;
  `NumberField.subsingleton_classGroup_integralClosure` and
  `NumberField.finrank_additive_units_integralClosure` transport triviality of the class
  group and the unit rank from `𝓞 L`.
* `NumberField.exists_eq_discr_mul_sq`,
  `NumberField.RingOfIntegers.isPrincipalIdealRing_of_finrank_eq_three_of_abs_discr_le`,
  `NumberField.Units.finrank_eq_one_of_finrank_eq_three_of_discr_neg` and
  `NumberField.Units.finrank_eq_two_of_finrank_eq_three_of_discr_pos`: the field discriminant is
  the discriminant of any integral `ℚ`-basis divided by a square; a cubic field with
  `|discr| ≤ 49` has trivial class group (Minkowski bound), and the sign of its discriminant
  determines the unit rank (Dirichlet).
* The instance `IsPrincipalIdealRing (𝓞 ℚ)`.
-/

@[expose] public section

/-!
### Rings of integers in finite extensions of number fields

The integral closure of `𝓞 K` in a finite extension `L` of a number field `K` is isomorphic to
the ring of integers of `L` (`NumberField.RingOfIntegers.algEquiv`); consequently the class number
theorem and (the finite-generation part of) Dirichlet's unit theorem apply to it.
-/

section NumberField

open NumberField

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

instance Rat.instIsPrincipalIdealRingRingOfIntegers : IsPrincipalIdealRing (𝓞 ℚ) :=
  .of_surjective (Rat.ringOfIntegersEquiv.symm : ℤ ≃+* 𝓞 ℚ) Rat.ringOfIntegersEquiv.symm.surjective

variable [NumberField K] [FiniteDimensional K L]

/-- The **class number theorem** for the integral closure of `𝓞 K` in a finite extension `L`
of the number field `K`: its class group is finite. -/
theorem NumberField.finite_classGroup_integralClosure :
    Finite (ClassGroup (integralClosure (𝓞 K) L)) :=
  have : NumberField L := .of_module_finite K L
  .of_equiv _ (ClassGroup.mulEquiv (RingOfIntegers.algEquiv K L _).toRingEquiv).toEquiv

/-- **Dirichlet's unit theorem** (finite generation) for the integral closure of `𝓞 K` in a
finite extension `L` of the number field `K`: its unit group is finitely generated. -/
theorem NumberField.fg_units_integralClosure :
    IsMulFG (integralClosure (𝓞 K) L)ˣ :=
  have : NumberField L := .of_module_finite K L
  .of_surjective _ (Units.mapEquiv (RingOfIntegers.algEquiv K L _).toMulEquiv).surjective

/-- If the ring of integers of `L` is a principal ideal domain, then the integral closure of
`𝓞 K` in `L` (being isomorphic to `𝓞 L`) has trivial class group. -/
theorem NumberField.subsingleton_classGroup_integralClosure (h : IsPrincipalIdealRing (𝓞 L)) :
    Subsingleton (ClassGroup (integralClosure (𝓞 K) L)) :=
  have : NumberField L := .of_module_finite K L
  have : IsPrincipalIdealRing (integralClosure (𝓞 K) L) :=
    .of_surjective (RingOfIntegers.algEquiv K L _).toRingEquiv.toRingHom (AlgEquiv.surjective _)
  Fintype.card_le_one_iff_subsingleton.mp card_classGroup_eq_one.le

/-- The unit group of the integral closure of `𝓞 K` in a finite extension `L` has the same
rank as that of `𝓞 L` (they are isomorphic). -/
theorem NumberField.finrank_additive_units_integralClosure :
    Module.finrank ℤ (Additive (integralClosure (𝓞 K) L)ˣ) =
      Module.finrank ℤ (Additive (𝓞 L)ˣ) :=
  have : NumberField L := .of_module_finite K L
  (MulEquiv.toAdditive (Units.mapEquiv
    (RingOfIntegers.algEquiv K L _).symm.toMulEquiv)).toIntLinearEquiv.finrank_eq

end NumberField

/-!
### Discriminants, class numbers, and unit ranks of cubic fields

The discriminant of a number field is the discriminant of any power basis with integral
generator divided by a square; consequently a cubic field whose power-basis discriminant is
at most `49` in absolute value has trivial class group (by the Minkowski bound), and the sign
of the power-basis discriminant determines the signature and hence, by Dirichlet's unit
theorem, the unit rank (`1` if negative, `2` if positive).
-/

section Discriminant

open NumberField Module

variable {K : Type*} [Field K] [NumberField K]

/-- The discriminant of a `ℚ`-basis of `K` of integral elements is the discriminant of `K` times
the square of an integer, the determinant of the integral change of basis from
`NumberField.integralBasis`. In particular `NumberField.discr K` divides it and has the same sign.
The `ℚ`-algebra structure on `K` is arbitrary: they all agree, but `AdjoinRoot g` carries one of
its own (and so its power basis), which is not reducibly `DivisionRing.toRatAlgebra`. -/
theorem NumberField.exists_eq_discr_mul_sq [Algebra ℚ K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℚ K) (hb : ∀ i, IsIntegral ℤ (b i)) {d : ℤ} (hd : Algebra.discr ℚ b = d) :
    ∃ q : ℤ, d = discr K * q ^ 2 := by
  obtain rfl := Subsingleton.elim ‹Algebra ℚ K› (DivisionRing.toRatAlgebra)
  let b₀ := (integralBasis K).reindex ((integralBasis K).indexEquiv b)
  have hP (i j : ι) : IsIntegral ℤ (b₀.toMatrix b i j) := by
    rw [Basis.toMatrix_apply, Basis.repr_reindex_apply,
      ← IsIntegralClosure.algebraMap_mk' (𝓞 K) (b j) (hb j), integralBasis_repr_apply]
    exact isIntegral_algebraMap
  obtain ⟨q, hq⟩ := IsIntegrallyClosed.isIntegral_iff.mp (IsIntegral.det hP)
  refine ⟨q, Int.cast_injective (α := ℚ) ?_⟩
  rw [← hd, ← b₀.toMatrix_map_vecMul b, Algebra.discr_of_matrix_vecMul, Basis.coe_reindex,
    Algebra.discr_reindex, ← coe_discr, ← hq, eq_intCast]
  push_cast
  ring

/-- The discriminant is negative exactly when the number of complex places is odd: its sign is
`(-1) ^ r₂` (`NumberField.sign_discr`). -/
theorem NumberField.discr_neg_iff_odd_nrComplexPlaces :
    discr K < 0 ↔ Odd (InfinitePlace.nrComplexPlaces K) := by
  rw [← Int.sign_eq_neg_one_iff_neg, sign_discr, neg_one_pow_eq_neg_one_iff_odd (by decide)]

/-- The discriminant is positive exactly when the number of complex places is even: its sign is
`(-1) ^ r₂` (`NumberField.sign_discr`). -/
theorem NumberField.discr_pos_iff_even_nrComplexPlaces :
    0 < discr K ↔ Even (InfinitePlace.nrComplexPlaces K) := by
  rw [← Int.sign_eq_one_iff_pos, sign_discr, neg_one_pow_eq_one_iff_even (by decide)]

variable (K) in
/-- **Dirichlet's unit theorem** in the form `r + r₂ + 1 = [K : ℚ]`, for the rank `r` of the unit
group and the number `r₂` of complex places. -/
theorem NumberField.Units.finrank_add_nrComplexPlaces_add_one :
    finrank ℤ (Additive (𝓞 K)ˣ) + InfinitePlace.nrComplexPlaces K + 1 = finrank ℚ K := by
  rw [Units.finrank_eq, Units.rank, ← InfinitePlace.card_add_two_mul_card_eq_rank]
  lia [Fintype.card_pos (α := InfinitePlace K),
    InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces K]

/-- A cubic number field with negative discriminant has unit rank `1`: its signature is
`(1, 1)`, so Dirichlet's unit theorem gives rank `1 + 1 - 1 = 1`. -/
theorem NumberField.Units.finrank_eq_one_of_finrank_eq_three_of_discr_neg (h3 : finrank ℚ K = 3)
    (hd : discr K < 0) : finrank ℤ (Additive (𝓞 K)ˣ) = 1 := by
  obtain ⟨k, hk⟩ := discr_neg_iff_odd_nrComplexPlaces.mp hd
  lia [finrank_add_nrComplexPlaces_add_one K]

/-- A cubic number field with positive discriminant has unit rank `2`: it is totally real,
so Dirichlet's unit theorem gives rank `3 - 1 = 2`. -/
theorem NumberField.Units.finrank_eq_two_of_finrank_eq_three_of_discr_pos (h3 : finrank ℚ K = 3)
    (hd : 0 < discr K) : finrank ℤ (Additive (𝓞 K)ˣ) = 2 := by
  obtain ⟨k, hk⟩ := discr_pos_iff_even_nrComplexPlaces.mp hd
  lia [finrank_add_nrComplexPlaces_add_one K, InfinitePlace.card_add_two_mul_card_eq_rank K]

/-- A cubic number field with `|discr K| ≤ 49` has a principal ring of integers: its Minkowski
bound is less than `2` for either signature. -/
theorem NumberField.RingOfIntegers.isPrincipalIdealRing_of_finrank_eq_three_of_abs_discr_le
    (h3 : finrank ℚ K = 3) (hd : |discr K| ≤ 49) : IsPrincipalIdealRing (𝓞 K) := by
  refine isPrincipalIdealRing_of_abs_discr_lt ?_
  have h2 := InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [h3] at h2
  have hd' : (|discr K| : ℝ) ≤ 49 := mod_cast hd
  have hpi := Real.pi_gt_d4
  set s := InfinitePlace.nrComplexPlaces K
  have hs : s ≤ 1 := by lia
  rw [h3]
  interval_cases s <;> norm_num <;> nlinarith

end Discriminant

end

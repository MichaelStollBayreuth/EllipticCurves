/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

public import EllipticCurves.InfiniteOrderExample
public import EllipticCurves.SelmerGroup
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs

import EllipticCurves.Mathlib.NumberField
import EllipticCurves.Mathlib.SelmerGroup
import EllipticCurves.MordellWeil
import EllipticCurves.SelmerGroupNumberField
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.NormNum.Prime

/-!
# Example: the Mordell-Weil group of `y² = x³ - x + 1` over `ℚ` is infinite cyclic

For the elliptic curve `E : y² = x³ - x + 1` over `ℚ`, the cubic `f = x³ - x + 1` is
irreducible with squarefree discriminant `-23`, so `W.discBadPrimes (𝓞 ℚ) = ∅` and the general
bound `WeierstrassCurve.Affine.two_mul_card_selmerGroup₂_le` applies: the cubic field
`ℚ[x]/(f)` (of discriminant `-23`) has trivial class group (via the Minkowski bound) and unit
rank `1` (via Dirichlet, since the discriminant is negative), so the 2-Selmer group of `E`
has order at most `(2 ^ (1 + 1))/2 = 2`.  Since `E(ℚ)` is torsion-free
(`InfiniteOrderExample`), the rank bound `2 ^ rank ≤ #Sel₂` gives `rank E(ℚ) ≤ 1`; being
finitely generated (Mordell-Weil), torsion-free, and nontrivial (it contains `P = (1, 1)`),
the Mordell-Weil group is free of rank exactly one: `E(ℚ) ≅ ℤ`.

## Main statements

* `InfiniteOrderExample.irreducible_f`: `x³ - x + 1` is irreducible over `ℚ` (via reduction
  modulo `2`).
* `InfiniteOrderExample.discBadPrimes_empty`: no finite place imposes an unramifiedness
  restriction beyond the norm condition.
* `InfiniteOrderExample.subsingleton_classGroup`: the cubic field of discriminant `-23` has
  trivial class group (its field discriminant divides `-23`, so the Minkowski bound applies).
* `InfiniteOrderExample.finrank_additive_units`: its unit group has rank `1` (its field
  discriminant is negative, so the signature is `(1, 1)`).
* `InfiniteOrderExample.card_selmerGroup₂_le_two`: the 2-Selmer group of `E` has order at
  most `2`.
* `InfiniteOrderExample.finrank_point_le_one`: the rank of `E(ℚ)` is at most `1`.
* `InfiniteOrderExample.nonempty_point_addEquiv_int`: **`E(ℚ) ≅ ℤ`** — combining the rank
  bound with the Mordell-Weil theorem, torsion-freeness, and the point `(1, 1)`.
-/

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine Polynomial IsDedekindDomain NumberField

namespace InfiniteOrderExample

instance : E.IsCharNeTwoNF := ⟨rfl, rfl⟩

/-! ### The cubic and its discriminant -/

/-- The cubic attached to `E` is `x³ - x + 1`, as a polynomial over `ℤ` base-changed
to `ℚ`. -/
lemma f_eq_map : E.f = (X ^ 3 - X + 1 : ℤ[X]).map (algebraMap ℤ ℚ) := by
  simp only [f, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_one, show E.a₂ = 0 from rfl, show E.a₄ = -1 from rfl,
    show E.a₆ = 1 from rfl, map_zero, map_one, Polynomial.C_neg]
  ring

/-- `x³ - x + 1` is irreducible over `ℚ`: it is monic and has no root modulo `2`. -/
lemma irreducible_f : Irreducible E.f := by
  have hmon : (X ^ 3 - X + 1 : ℤ[X]).Monic := by monicity!
  have hmod : ((X ^ 3 - X + 1 : ℤ[X]).map (Int.castRingHom (ZMod 2))) = X ^ 3 + X + 1 := by
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one]
    rw [sub_eq_add_neg, CharTwo.neg_eq]
  have hirr2 : Irreducible ((X ^ 3 - X + 1 : ℤ[X]).map (Int.castRingHom (ZMod 2))) := by
    rw [hmod]
    have hdeg : (X ^ 3 + X + 1 : (ZMod 2)[X]).natDegree = 3 := by compute_degree!
    refine irreducible_of_degree_le_three_of_not_isRoot ?_ fun x ↦ ?_
    · rw [hdeg]; decide
    · -- `fin_cases` would give `Fin.mk` terms, only defeq to `ZMod 2`, which `simp` and `rw`
      -- no longer see through; evaluate the polynomial first and decide over all of `ZMod 2`
      simp only [IsRoot.def, eval_add, eval_pow, eval_X, eval_one]
      revert x
      decide
  rw [f_eq_map]
  exact hmon.irreducible_map_fraction_map_of_irreducible_map (Int.castRingHom (ZMod 2)) hirr2

/-- The discriminant of the cubic is `-23`. -/
lemma discr_f_E : E.f.discr = -23 := by
  rw [discr_f, show E.a₂ = 0 from rfl, show E.a₄ = -1 from rfl, show E.a₆ = 1 from rfl]
  norm_num

/-! ### No unramifiedness restrictions: `discBadPrimes (𝓞 ℚ) = ∅` -/

/-- `-23` is squarefree in the ring of integers of `ℚ`, being squarefree in `ℤ`. -/
lemma squarefree_neg23 : Squarefree (-23 : 𝓞 ℚ) := by
  have hZ : Squarefree (-23 : ℤ) := Int.squarefree_natAbs.mp <| by
    norm_num
    exact (by norm_num : Nat.Prime 23).squarefree
  simpa using hZ.map Rat.ringOfIntegersEquiv.symm

/-- No finite place of `ℚ` imposes an unramifiedness restriction on the 2-Selmer group of `E`:
the coefficients are integers and `disc f = -23` is squarefree. -/
lemma discBadPrimes_empty : E.discBadPrimes (𝓞 ℚ) = ∅ :=
  E.discBadPrimes_eq_empty_of_squarefree (𝓞 ℚ)
    ⟨0, by rw [map_zero, show E.a₂ = 0 from rfl]⟩
    ⟨-1, by rw [map_neg, map_one, show E.a₄ = -1 from rfl]⟩
    ⟨1, by rw [map_one, show E.a₆ = 1 from rfl]⟩
    (δ := -23) (by rw [map_neg, map_ofNat, discr_f_E]) squarefree_neg23

/-! ### The arithmetic of the cubic field of discriminant `-23`

The two inputs are standard facts about the cubic field `L = ℚ[x]/(x³ - x + 1)` (LMFDB label
3.1.23.1): its class group is trivial (via the Minkowski bound) and its unit group has rank `1`
(via Dirichlet, since the discriminant is negative). Both are derived from the key fact
`InfiniteOrderExample.exists_eq_discr_mul_sq`: the field discriminant times a square is `-23`.
-/

private lemma coe_factors_eq (p : E.f.Factors) : (p : ℚ[X]) = E.f :=
  Factors.coe_eq irreducible_f E.monic_f p

private lemma isIntegral_root (p : E.f.Factors) :
    IsIntegral ℤ (AdjoinRoot.root (p : ℚ[X])) := by
  obtain ⟨g, hg, he⟩ := AdjoinRoot.isIntegralElem_root_of_map (algebraMap ℤ ℚ)
    (by monicity! : (X ^ 3 - X + 1 : ℤ[X]).Monic)
    (f_eq_map.symm.trans (coe_factors_eq p).symm)
  exact ⟨g, hg, by
    rwa [RingHom.ext_int (algebraMap ℤ (AdjoinRoot (p : ℚ[X])))
      ((algebraMap ℚ _).comp (algebraMap ℤ ℚ))]⟩

private lemma finrank_adjoinRoot (p : E.f.Factors) :
    Module.finrank ℚ (AdjoinRoot (p : ℚ[X])) = 3 := by
  rw [AdjoinRoot.finrank_eq_natDegree p.ne_zero, coe_factors_eq p, natDegree_f]

/-- The discriminant of the cubic field `ℚ[x]/(x³ - x + 1)` times a square is `-23` (in fact
the discriminant *is* `-23`, but divisibility and sign are all that is needed). -/
lemma exists_eq_discr_mul_sq (p : E.f.Factors) :
    ∃ q : ℤ, -23 = NumberField.discr (AdjoinRoot (p : ℚ[X])) * q ^ 2 := by
  have := AdjoinRoot.isSeparable_of_separable (E.separable_f.of_dvd p.dvd)
  have hder : (derivative (p : ℚ[X])).natDegree = (p : ℚ[X]).natDegree - 1 := by
    rw [coe_factors_eq p, natDegree_f]
    exact E.natDegree_derivative_f (by norm_num)
  have hdisc := AdjoinRoot.discr_powerBasis_eq_discr (K := ℚ) p.monic hder
  rw [congrArg Polynomial.discr (coe_factors_eq p), discr_f_E] at hdisc
  refine NumberField.exists_eq_discr_mul_sq (AdjoinRoot.powerBasis p.ne_zero).basis
    (fun i ↦ ?_) (mod_cast hdisc)
  rw [PowerBasis.coe_basis, AdjoinRoot.powerBasis_gen]
  exact (isIntegral_root p).pow _

/-- The ring of integers of the cubic field `ℚ[x]/(x³ - x + 1)` of discriminant `-23` has
trivial class group: the field discriminant divides `-23`, so the Minkowski bound
`(3!/3³)·(4/π)·√23 < 2` shows that every ideal class contains an integral ideal of
norm `1`. -/
theorem subsingleton_classGroup (p : E.f.Factors) :
    Subsingleton (ClassGroup (E.ringOfIntegersFactor (𝓞 ℚ) p)) := by
  refine NumberField.subsingleton_classGroup_integralClosure ℚ _ ?_
  refine RingOfIntegers.isPrincipalIdealRing_of_finrank_eq_three_of_abs_discr_le
    (finrank_adjoinRoot p) ?_
  obtain ⟨q, hq⟩ := exists_eq_discr_mul_sq p
  lia [Int.le_of_dvd (by norm_num) ((abs_dvd _ _).mpr (dvd_neg.mp ⟨q ^ 2, hq⟩))]

/-- The unit group of the ring of integers of `ℚ[x]/(x³ - x + 1)` has rank `1`: the field
discriminant is negative (it times a square is `-23`), so the field has exactly one real and
one complex place, and Dirichlet's unit theorem gives rank `1 + 1 - 1 = 1`. -/
theorem finrank_additive_units (p : E.f.Factors) :
    Module.finrank ℤ (Additive (E.ringOfIntegersFactor (𝓞 ℚ) p)ˣ) = 1 := by
  obtain ⟨q, hq⟩ := exists_eq_discr_mul_sq p
  have hneg : NumberField.discr (AdjoinRoot (p : ℚ[X])) < 0 := by nlinarith [sq_nonneg q]
  exact (NumberField.finrank_additive_units_integralClosure ℚ _).trans
    (Units.finrank_eq_one_of_finrank_eq_three_of_discr_neg (finrank_adjoinRoot p) hneg)

instance (p : E.f.Factors) : IsMulFG (E.ringOfIntegersFactor (𝓞 ℚ) p)ˣ :=
  NumberField.fg_units_integralClosure ℚ (AdjoinRoot (p : ℚ[X]))

/-! ### The Selmer group bound and the rank bound -/

/-- **The 2-Selmer group of `E : y² = x³ - x + 1` over `ℚ` has order at most `2`.** -/
theorem card_selmerGroup₂_le_two :
    Nat.card (E.selmerGroup₂ (𝓞 ℚ) (fun v : InfinitePlace ℚ ↦ v.Completion)) ≤ 2 := by
  have : Unique E.f.Factors := Polynomial.Factors.unique irreducible_f E.monic_f
  have : ∀ p : E.f.Factors, Subsingleton (ClassGroup (E.ringOfIntegersFactor (𝓞 ℚ) p)) :=
    subsingleton_classGroup
  have h := E.two_mul_card_selmerGroup₂_le discBadPrimes_empty
    (not_isSquare_of_neg neg_one_lt_zero)
  rw [Fintype.prod_unique, finrank_additive_units] at h
  lia

/-- **The rank of `E(ℚ)` is at most `1`**: combine the Selmer
bound with `2 ^ rank ∣ #(im μ) ≤ #Sel₂` and the torsion-freeness of `E(ℚ)`. -/
theorem finrank_point_le_one : Module.finrank ℤ E.Point ≤ 1 := by
  have : Unique E.f.Factors := Polynomial.Factors.unique irreducible_f E.monic_f
  have : ∀ p : E.f.Factors, Subsingleton (ClassGroup (E.ringOfIntegersFactor (𝓞 ℚ) p)) :=
    subsingleton_classGroup
  have (p : E.f.Factors) : Finite (ClassGroup (E.ringOfIntegersFactor (𝓞 ℚ) p)) :=
    Finite.of_subsingleton
  have hfg : IsAddFG E.Point := fg_point_of_numberField
  have hfin : Finite (E.selmerGroup₂ (𝓞 ℚ) (fun v : InfinitePlace ℚ ↦ v.Completion)) :=
    E.finite_selmerGroup₂
  have h := E.pow_rank_le_card_of_range_μ_le (E.range_μ_le_selmerGroup₂ (𝓞 ℚ)
    (fun v : InfinitePlace ℚ ↦ v.Completion))
  rw [AddMonoidHom.ker_nsmulAddMonoidHom two_ne_zero, AddSubgroup.card_bot, mul_one] at h
  have h2 := h.trans card_selmerGroup₂_le_two
  exact (Nat.pow_le_pow_iff_right one_lt_two).mp (h2.trans_eq (pow_one 2).symm)

/-- **The Mordell-Weil group of `y² = x³ - x + 1` over `ℚ` is infinite cyclic**: `E(ℚ)` is
finitely generated (the Mordell-Weil theorem), torsion-free, nontrivial (it contains
`P = (1, 1)`), and of rank at most `1`, hence free of rank exactly `1`. -/
theorem nonempty_point_addEquiv_int : Nonempty (E.Point ≃+ ℤ) := by
  have : IsAddFG E.Point := fg_point_of_numberField
  have : Nontrivial E.Point := nontrivial_of_ne P 0 (Point.some_ne_zero _)
  exact AddCommGroup.nonempty_addEquiv_int_of_finrank_le_one finrank_point_le_one

end InfiniteOrderExample

end

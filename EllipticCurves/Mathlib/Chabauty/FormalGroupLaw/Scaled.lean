/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

public import EllipticCurves.Mathlib.Chabauty.FormalGroupLaw.Log

import EllipticCurves.Mathlib.Chabauty.FormalGroupLaw.Invariance
import EllipticCurves.Mathlib.Chabauty.MvPowerSeriesComp
import EllipticCurves.Mathlib.Finsupp

/-!
# The scaled formal group law

For a formal group law `Φ` over `O` with components `F` and an element `c : O`, the `c`-scaled
formal group law `ChabautyColeman.FormalGroupLaw.scaledF` is `F(cX, cY)/c`; its coefficients lie
in `O` because `F` has no constant term. The additivity of the formal logarithm descends to it:
if `f : O →+* K` is an injective homomorphism into a field of characteristic zero and the base
change of the series `HL i` over `O` is the `f c`-rescaling of the logarithm of `Φ.map f`, then
`HL(scaledF(X, Y)) = HL(X) + HL(Y)` over `O`
(`ChabautyColeman.FormalGroupLaw.subst_scaledF_descent`).

## Main definitions

* `ChabautyColeman.FormalGroupLaw.scaledF`: the `c`-scaled formal group law.

## Main statements

* `ChabautyColeman.FormalGroupLaw.smul_scaledF`,
  `ChabautyColeman.FormalGroupLaw.map_scaledF_smul`: `c` times the `c`-scaled law is the
  `c`-rescaling of `F`, over `O` and after base change.
* `ChabautyColeman.FormalGroupLaw.subst_scaledF_descent`: the additivity of the scaled logarithm
  for the scaled formal group law.
-/

@[expose] public section

open MvPowerSeries

namespace ChabautyColeman.FormalGroupLaw

/-! ### The `c`-scaled formal group law -/

section ScaledF

variable {O : Type*} [CommRing O] {ι : Type*} (Φ : FormalGroupLaw O ι) (c : O)

/-- The `c`-scaled formal group law: `F(cX, cY)/c`, integral because `F` has no constant
term. -/
noncomputable def scaledF (j : ι) : MvPowerSeries (ι ⊕ ι) O :=
  fun d ↦ c ^ (d.degree - 1) * coeff d (Φ.F j)

@[simp]
theorem coeff_scaledF (j : ι) (d : ι ⊕ ι →₀ ℕ) :
    coeff d (Φ.scaledF c j) = c ^ (d.degree - 1) * coeff d (Φ.F j) := rfl

theorem constantCoeff_scaledF (j : ι) : constantCoeff (Φ.scaledF c j) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_scaledF, map_zero Finsupp.degree,
    coeff_zero_eq_constantCoeff_apply, Φ.zero_constantCoeff, mul_zero]

/-- Multiplying the `c`-scaled formal group law by `c` gives `F(cX, cY)`. -/
theorem smul_scaledF (j : ι) : c • Φ.scaledF c j = rescale (fun _ ↦ c) (Φ.F j) := by
  ext d
  rw [MvPowerSeries.coeff_smul, coeff_scaledF, coeff_rescale, Finsupp.prod_pow_eq_pow_degree,
    ← mul_assoc]
  rcases eq_or_ne d.degree 0 with h0 | h0
  · obtain rfl : d = 0 := (Finsupp.degree_eq_zero_iff d).mp h0
    simp [Φ.zero_constantCoeff]
  · rw [mul_pow_sub_one h0]

variable [Finite ι] in
theorem hasSubst_scaledF : MvPowerSeries.HasSubst (Φ.scaledF c) :=
  hasSubst_of_constantCoeff_zero fun j ↦ Φ.constantCoeff_scaledF c j

end ScaledF

/-! ### Descent of the logarithm additivity to the `c`-scaled level -/

section Descent

variable {O : Type*} [CommRing O] {ι : Type*} [Finite ι] {K : Type*} [CommRing K]
  {f : O →+* K} {c : O} (Φ : FormalGroupLaw O ι)

private lemma subst_smulX_subst_X_comp (e : ι → ι ⊕ ι) (L : MvPowerSeries ι K) :
    MvPowerSeries.subst (fun t : ι ⊕ ι ↦ f c • (X t : MvPowerSeries (ι ⊕ ι) K))
        (MvPowerSeries.subst (fun s : ι ↦ (X (e s) : MvPowerSeries (ι ⊕ ι) K)) L) =
      MvPowerSeries.subst (fun s : ι ↦ f c • (X (e s) : MvPowerSeries (ι ⊕ ι) K)) L := by
  rw [← Function.comp_def X e, ← rename_eq_subst,
    subst_rename e (hasSubst_of_constantCoeff_zero fun _ ↦ by simp)]
  rfl

private lemma map_subst_X_comp (e : ι → ι ⊕ ι) {H : MvPowerSeries ι O} {L : MvPowerSeries ι K}
    (hH : MvPowerSeries.map f H = rescale (fun _ ↦ f c) L) :
    MvPowerSeries.map f
        (MvPowerSeries.subst (fun s : ι ↦ (X (e s) : MvPowerSeries (ι ⊕ ι) O)) H) =
      MvPowerSeries.subst (fun s : ι ↦ f c • (X (e s) : MvPowerSeries (ι ⊕ ι) K)) L := by
  have heO : HasSubst fun s : ι ↦ (X (e s) : MvPowerSeries (ι ⊕ ι) O) :=
    hasSubst_of_constantCoeff_zero fun s ↦ by simp
  have heK : HasSubst fun s : ι ↦ (X (e s) : MvPowerSeries (ι ⊕ ι) K) :=
    hasSubst_of_constantCoeff_zero fun s ↦ by simp
  have hcX : HasSubst fun j : ι ↦ f c • (X j : MvPowerSeries ι K) :=
    hasSubst_of_constantCoeff_zero fun s ↦ by simp
  have hXe : (fun s : ι ↦ MvPowerSeries.map f (X (e s) : MvPowerSeries (ι ⊕ ι) O)) =
      fun s : ι ↦ (X (e s) : MvPowerSeries (ι ⊕ ι) K) :=
    funext fun s ↦ MvPowerSeries.map_X f (e s)
  rw [map_subst heO, hXe, hH, rescale_const_eq_subst, subst_comp_subst_apply hcX heK]
  congr 1
  funext s
  rw [subst_smul heK, subst_X heK]

/-- After base change along `f`, the `c`-scaled formal group law times `f c` is the
`f c`-rescaling of `F`. -/
theorem map_scaledF_smul (j : ι) :
    f c • MvPowerSeries.map f (Φ.scaledF c j) = rescale (fun _ ↦ f c) ((Φ.map f).F j) := by
  ext d
  simpa [coeff_rescale, map_finsuppProd] using congr(f (coeff d $(Φ.smul_scaledF c j)))

end Descent

section DescentLog

variable {O : Type*} [CommRing O] {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K]
  [CharZero K] {f : O →+* K} {c : O} (Φ : FormalGroupLaw O ι)

/-- The descended additivity identity: the `c`-scaled logarithm is additive for the
`c`-scaled formal group law, over `O`. -/
theorem subst_scaledF_descent (hf : Function.Injective f) {HL : ι → MvPowerSeries ι O}
    (hHL : ∀ j, MvPowerSeries.map f (HL j) = rescale (fun _ ↦ f c) ((Φ.map f).log j)) (i : ι) :
    MvPowerSeries.subst (Φ.scaledF c) (HL i) =
      MvPowerSeries.subst (fun s : ι ↦ (X (Sum.inl s) : MvPowerSeries (ι ⊕ ι) O)) (HL i) +
        MvPowerSeries.subst (fun s : ι ↦ (X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) O)) (HL i) := by
  apply MvPowerSeries.map_injective f hf
  rw [map_add, map_subst_X_comp Sum.inl (hHL i), map_subst_X_comp Sum.inr (hHL i),
    map_subst (Φ.hasSubst_scaledF c), hHL, subst_rescale ((Φ.hasSubst_scaledF c).map f),
    funext Φ.map_scaledF_smul, ← rescale_subst (Φ.map f).hasSubst_F, (Φ.map f).log_subst_F,
    map_add, rescale_const_eq_subst, rescale_const_eq_subst, subst_smulX_subst_X_comp,
    subst_smulX_subst_X_comp]

end DescentLog

end ChabautyColeman.FormalGroupLaw

end

/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
-- Vendored from the Chabauty project (`Chabauty/Series/LogIso.lean`).

module

public import EllipticCurves.Mathlib.Chabauty.ExpConverge

/-!
# Rescaling and substitution of multivariate power series

General facts on `MvPowerSeries.rescale`, `MvPowerSeries.subst` and `MvPowerSeries.map` used by
the scaled formal logarithm of `EllipticCurves.Mathlib.AdicFormalGroupLog`.
-/

@[expose] public section


open MvPowerSeries

namespace ChabautyColeman.FormalGroupLaw

section Helpers

variable {O : Type*} [CommRing O] {ι : Type*} {K : Type*} [CommRing K]
  {f : O →+* K}

theorem map_injective_of_injective (hf : Function.Injective f) :
    Function.Injective (MvPowerSeries.map (σ := ι) f) := fun φ ψ h ↦ by
  ext d; exact hf (by rw [← coeff_map, ← coeff_map, h])

theorem rescale_const_eq_subst (c : K) (L : MvPowerSeries ι K) :
    rescale (fun _ ↦ c) L = subst (fun j ↦ c • X j) L := by
  rw [rescale_eq_subst]; rfl

end Helpers

theorem _root_.MvPowerSeries.subst_rescale {σ τ R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] {a : σ → MvPowerSeries τ S} (ha : HasSubst a) (c : σ → R)
    (f : MvPowerSeries σ R) :
    subst a (rescale c f) = subst (fun s ↦ c s • a s) f := by
  rw [rescale_eq_subst, subst_comp_subst_apply (HasSubst.smul_X c) ha]
  simp [subst_smul ha, subst_X ha]

theorem _root_.MvPowerSeries.rescale_subst {σ τ R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] {a : σ → MvPowerSeries τ S} (ha : HasSubst a) (c : τ → S)
    (f : MvPowerSeries σ R) :
    rescale c (subst a f) = subst (fun s ↦ rescale c (a s)) f := by
  simp_rw [rescale_eq_subst, subst_comp_subst_apply ha (HasSubst.smul_X c)]

end ChabautyColeman.FormalGroupLaw

end

/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation

import Mathlib.Tactic.NoncommRing

/-!
# The residue map on `v`-integral elements of the fraction field

Let `R` be a Dedekind domain with fraction field `K` and let `v` be a height-one prime of `R`.
An element of `K` of `v`-adic valuation at most `1` is congruent to an element of `R` modulo
elements of valuation `< 1`
(`IsDedekindDomain.HeightOneSpectrum.exists_valuation_sub_lt_of_integer`), and the class in
`R ⧸ v.asIdeal` of such an approximant does not depend on its choice.  This file packages the
resulting *residue map* as a ring homomorphism
`residueHom : (v.valuation K).integer →+* R ⧸ v.asIdeal`
on the subring of `v`-integral elements of `K`, extending `Ideal.Quotient.mk v.asIdeal`
(`IsDedekindDomain.HeightOneSpectrum.residueHom_algebraMap`, and as an identity of ring
homomorphisms `IsDedekindDomain.HeightOneSpectrum.residueHom_comp_algebraMap`); an unfolding
requires only *some* approximant (`IsDedekindDomain.HeightOneSpectrum.residueHom_eq`).

It also provides the `R`-algebra structure on `(v.valuation K).integer` and the `Field`
instance on `R ⧸ v.asIdeal` (the ideal is maximal).
-/

@[expose] public section

/-- If `a` and `b` approximate `x` and `y` within `g`, and `a` and `y` are integral, then `a * b`
approximates `x * y` within `g`. -/
theorem Valuation.map_mul_sub_mul_lt {R Γ₀ : Type*} [Ring R] [LinearOrderedCommMonoidWithZero Γ₀]
    (v : Valuation R Γ₀) {a b x y : R} {g : Γ₀} (ha : v a ≤ 1) (hy : v y ≤ 1)
    (hax : v (a - x) < g) (hby : v (b - y) < g) :
    v (a * b - x * y) < g := by
  rw [show a * b - x * y = a * (b - y) + (a - x) * y by noncomm_ring]
  exact v.map_add_lt (map_mul v .. ▸ mul_lt_of_le_one_of_lt ha hby)
    (map_mul v .. ▸ mul_lt_of_lt_of_le_one hax hy)

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K] (v : HeightOneSpectrum R)

/- Implementation note (upstreaming): Mathlib deliberately keeps `Ideal.Quotient.field` a *local*
instance (cf. `RingTheory/DedekindDomain/Different.lean`, `RingTheory/Artinian/Module.lean`),
since maximality of a general ideal is not inferable.  Here the ideal is `v.asIdeal` for a
height-one prime `v` of a Dedekind domain, whose maximality is an instance
(`HeightOneSpectrum.isMaximal`), so the `Field` instance is keyed on `v` and safe to make global;
be prepared to demote it to a local instance if upstream review prefers that. -/
noncomputable instance instFieldQuotientAsIdeal : Field (R ⧸ v.asIdeal) := Ideal.Quotient.field _

noncomputable instance instAlgebraValuationInteger : Algebra R (v.valuation K).integer :=
  ((algebraMap R K).codRestrict (v.valuation K).integer fun r ↦ v.valuation_le_one r).toAlgebra

instance instIsScalarTowerValuationInteger : IsScalarTower R (v.valuation K).integer K :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

@[simp] lemma coe_algebraMap_integer (r : R) :
    (algebraMap R (v.valuation K).integer r : K) = algebraMap R K r := rfl

/-- The distinguished `R`-approximant of a `v`-integral element of `K` (an element of `R`
congruent to it modulo valuation `< 1`).  Implementation detail of
`IsDedekindDomain.HeightOneSpectrum.residueHom`; use that (and
`IsDedekindDomain.HeightOneSpectrum.residueHom_eq`) instead. -/
noncomputable def residueAux (x : (v.valuation K).integer) : R :=
  (v.exists_valuation_sub_lt_of_integer x.prop 1).choose

private lemma valuation_sub_residueAux_lt (x : (v.valuation K).integer) :
    v.valuation K (algebraMap R K (residueAux v x) - x) < 1 :=
  lt_of_lt_of_eq (v.exists_valuation_sub_lt_of_integer x.prop 1).choose_spec Units.val_one

/-- Two `R`-approximants of the same `v`-integral element agree modulo `v`. -/
private lemma mk_eq_mk_of_close {x : (v.valuation K).integer} {a b : R}
    (ha : v.valuation K (algebraMap R K a - x) < 1)
    (hb : v.valuation K (algebraMap R K b - x) < 1) :
    Ideal.Quotient.mk v.asIdeal a = Ideal.Quotient.mk v.asIdeal b := by
  rw [Ideal.Quotient.eq, ← intValuation_lt_one_iff_mem, ← valuation_of_algebraMap (K := K),
    Algebra.cast, map_sub (algebraMap R K)]
  simpa using (v.valuation K).map_sub_lt ha hb

/-- An approximant of a `v`-integral element is itself `v`-integral in `K`. -/
private lemma valuation_le_one_of_close {x : (v.valuation K).integer} {a : R}
    (ha : v.valuation K (algebraMap R K a - x) < 1) :
    v.valuation K (algebraMap R K a) ≤ 1 := by
  simpa using (v.valuation K).map_add_le ha.le x.prop

/-- The **residue map** on the `v`-integral elements of `K`, with values in the residue field
`R ⧸ v.asIdeal`: the class of any `R`-approximant within valuation `< 1`.  It extends
`Ideal.Quotient.mk v.asIdeal` (`IsDedekindDomain.HeightOneSpectrum.residueHom_algebraMap`). -/
noncomputable def residueHom : (v.valuation K).integer →+* R ⧸ v.asIdeal where
  toFun x := Ideal.Quotient.mk v.asIdeal (residueAux v x)
  map_one' := by
    rw [mk_eq_mk_of_close v (valuation_sub_residueAux_lt v 1) (b := 1) (by simp), map_one]
  map_mul' x y := by
    rw [← map_mul]
    refine mk_eq_mk_of_close v (valuation_sub_residueAux_lt v (x * y)) ?_
    have hx := valuation_sub_residueAux_lt v x
    rw [map_mul, Subring.coe_mul]
    exact Valuation.map_mul_sub_mul_lt _ (valuation_le_one_of_close v hx) y.prop hx
      (valuation_sub_residueAux_lt v y)
  map_zero' := by
    rw [mk_eq_mk_of_close v (valuation_sub_residueAux_lt v 0) (b := 0) (by simp), map_zero]
  map_add' x y := by
    rw [← map_add]
    refine mk_eq_mk_of_close v (valuation_sub_residueAux_lt v (x + y)) ?_
    rw [map_add, Subring.coe_add, add_sub_add_comm]
    exact Valuation.map_add_lt _ (valuation_sub_residueAux_lt v x)
      (valuation_sub_residueAux_lt v y)

/-- Unfolding lemma for `IsDedekindDomain.HeightOneSpectrum.residueHom`: the residue of `x` is the
class of *any* `R`-approximant of `x` within valuation `< 1`. -/
lemma residueHom_eq {x : (v.valuation K).integer} {a : R}
    (h : v.valuation K (algebraMap R K a - x) < 1) :
    residueHom v x = Ideal.Quotient.mk v.asIdeal a :=
  mk_eq_mk_of_close v (valuation_sub_residueAux_lt v x) h

@[simp] lemma residueHom_algebraMap (r : R) :
    residueHom v (algebraMap R (v.valuation K).integer r) = Ideal.Quotient.mk v.asIdeal r :=
  residueHom_eq v (by simp)

lemma residueHom_comp_algebraMap :
    (residueHom v).comp (algebraMap R (v.valuation K).integer) = algebraMap R (R ⧸ v.asIdeal) :=
  RingHom.ext (residueHom_algebraMap v)

end IsDedekindDomain.HeightOneSpectrum

end

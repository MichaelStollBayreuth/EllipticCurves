/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
-- Vendored from the Chabauty project (`Chabauty/Series/FormalGroupLaw/Points.lean`).

module

public import EllipticCurves.Mathlib.Chabauty.FormalGroupLaw.Basic

/-!
# Points of a formal group law in the maximal ideal

In the standing setting of the `p`-adic kit and for finite `ι`, the tuples
`ChabautyColeman.FormalGroupLaw.Points` with entries in the maximal ideal form a commutative
monoid under evaluation of `F` (addition is total on `𝔪`-tuples since the values of series with
vanishing constant term stay in `𝔪`); each monoid axiom is the corresponding formal axiom of
`F`, evaluated via `ChabautyColeman.MvPSeries.eval_subst`. Inverses are not constructed here.

## Main definitions
* `ChabautyColeman.FormalGroupLaw.Points`: the `𝔪`-tuples, with their `AddCommMonoid` structure.

Blueprint node: `def:fgl`.
-/

@[expose] public section


open MvPowerSeries IsLocalRing Filter Topology
open scoped MvPowerSeries.WithPiTopology

namespace ChabautyColeman

namespace FormalGroupLaw

variable {O : Type*} [CommRing O] {ι : Type*} (Φ : FormalGroupLaw O ι)
variable [IsLocalRing O]

/-- The `𝔪`-points of a formal group law: tuples with entries in the maximal ideal.
The group law is evaluation of `F`. -/
def Points (_Φ : FormalGroupLaw O ι) := ι → maximalIdeal O

instance : Zero Φ.Points := ⟨fun _ ↦ 0⟩

@[simp]
lemma zero_apply_coe (i : ι) : ((0 : Φ.Points) i : O) = 0 := rfl

/-- The evaluation-point family attached to a pair of points: the first block of
variables gets `z`, the second `w`. -/
def pairFam (z w : Φ.Points) : ι ⊕ ι → O :=
  Sum.elim (fun j ↦ (z j : O)) fun j ↦ (w j : O)

lemma pairFam_mem (z w : Φ.Points) (s : ι ⊕ ι) :
    pairFam Φ z w s ∈ maximalIdeal O := by
  rcases s with j | j
  · exact (z j).prop
  · exact (w j).prop

section points

variable [UniformSpace O] [Fact (IsAdic (maximalIdeal O))] [Finite ι]

lemma hasEval_coe (z : Φ.Points) :
    MvPowerSeries.HasEval fun j : ι ↦ (z j : O) :=
  MvPSeries.hasEval_of_mem fun j ↦ (z j).prop

lemma hasEval_pairFam (z w : Φ.Points) :
    MvPowerSeries.HasEval (pairFam Φ z w) :=
  MvPSeries.hasEval_of_mem (pairFam_mem Φ z w)

variable [IsUniformAddGroup O] [CompleteSpace O] [T2Space O] [IsTopologicalRing O]

noncomputable instance : Add Φ.Points :=
  ⟨fun z w i ↦ ⟨MvPSeries.eval (pairFam Φ z w) (Φ.F i),
    MvPSeries.eval_mem_maximalIdeal (hasEval_pairFam Φ z w) (pairFam_mem Φ z w) (Φ.F i)
      (by rw [Φ.zero_constantCoeff i]; exact zero_mem _)⟩⟩

@[simp]
lemma add_apply_coe (z w : Φ.Points) (i : ι) :
    ((z + w) i : O) = MvPSeries.eval (pairFam Φ z w) (Φ.F i) := rfl

/-- Evaluating the left associativity family `(F(X, Y), Z)` at `(z, w, u)` gives the pair
`(z + w, u)`. -/
lemma eval_assocLeftFam (z w u : Φ.Points) :
    (fun s ↦ MvPSeries.eval (Sum.elim (fun j ↦ (z j : O)) (pairFam Φ w u))
      (assocLeftFam Φ.F s)) = pairFam Φ (z + w) u := by
  have hp : MvPowerSeries.HasEval (Sum.elim (fun j ↦ (z j : O)) (pairFam Φ w u)) :=
    MvPSeries.hasEval_of_mem (Sum.forall.2 ⟨fun j ↦ (z j).prop, pairFam_mem Φ w u⟩)
  ext (j | j)
  · simp only [assocLeftFam, Sum.elim_inl, MvPSeries.eval_subst hp hasSubst_emb12]
    simp only [pairFam, Sum.elim_inl, add_apply_coe]
    congr 1
    ext (a | b) <;> simp
  · simp [assocLeftFam, pairFam]

/-- Evaluating the right associativity family `(X, F(Y, Z))` at `(z, w, u)` gives the pair
`(z, w + u)`. -/
lemma eval_assocRightFam (z w u : Φ.Points) :
    (fun s ↦ MvPSeries.eval (Sum.elim (fun j ↦ (z j : O)) (pairFam Φ w u))
      (assocRightFam Φ.F s)) = pairFam Φ z (w + u) := by
  have hp : MvPowerSeries.HasEval (Sum.elim (fun j ↦ (z j : O)) (pairFam Φ w u)) :=
    MvPSeries.hasEval_of_mem (Sum.forall.2 ⟨fun j ↦ (z j).prop, pairFam_mem Φ w u⟩)
  ext (j | j)
  · simp [assocRightFam, pairFam]
  · simp only [assocRightFam, Sum.elim_inr, MvPSeries.eval_subst hp hasSubst_emb23]
    simp only [pairFam, Sum.elim_inr, add_apply_coe]
    congr 1
    ext (a | b) <;> simp

protected lemma Points.add_zero (z : Φ.Points) : z + 0 = z := by
  refine funext fun i ↦ Subtype.ext ?_
  have h := congr(MvPSeries.eval (fun j ↦ (z j : O)) $(Φ.add_zero' i))
  rw [MvPSeries.eval_subst (hasEval_coe Φ z) hasSubst_unitR, MvPSeries.eval_X] at h
  rw [add_apply_coe, ← h]
  congr 1
  ext (j | j) <;> simp [pairFam]

protected lemma Points.add_comm (z w : Φ.Points) : z + w = w + z := by
  refine funext fun i ↦ Subtype.ext ?_
  have h := congr(MvPSeries.eval (pairFam Φ z w) $(Φ.comm' i))
  rw [MvPSeries.eval_subst (hasEval_pairFam Φ z w) hasSubst_swap] at h
  rw [add_apply_coe, add_apply_coe, ← h]
  congr 1
  ext (j | j) <;> simp [pairFam]

noncomputable instance : AddCommMonoid Φ.Points where
  add := (· + ·)
  zero := 0
  nsmul := nsmulRec
  add_zero := Points.add_zero Φ
  zero_add z := (Points.add_comm Φ 0 z).trans (Points.add_zero Φ z)
  add_comm := Points.add_comm Φ
  add_assoc z w u := funext fun i ↦ Subtype.ext <| by
    have hp : MvPowerSeries.HasEval (Sum.elim (fun j ↦ (z j : O)) (pairFam Φ w u)) :=
      MvPSeries.hasEval_of_mem (Sum.forall.2 ⟨fun j ↦ (z j).prop, pairFam_mem Φ w u⟩)
    have h := congr(MvPSeries.eval (Sum.elim (fun j ↦ (z j : O)) (pairFam Φ w u)) $(Φ.assoc' i))
    rw [MvPSeries.eval_subst hp (hasSubst_assocLeft Φ),
      MvPSeries.eval_subst hp (hasSubst_assocRight Φ), eval_assocLeftFam,
      eval_assocRightFam] at h
    rwa [add_apply_coe, add_apply_coe]

end points

end FormalGroupLaw

end ChabautyColeman

end

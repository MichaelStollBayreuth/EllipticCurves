/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
-- Vendored from the Chabauty project (`Chabauty/Series/FormalGroupLaw/Basic.lean`).

module

public import EllipticCurves.Mathlib.Chabauty.MvPSeries
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Finsupp.Weight
public import EllipticCurves.Mathlib.Chabauty.MvPowerSeriesComp

/-!
# Formal group laws: structure, differential matrix, base change

`ChabautyColeman.FormalGroupLaw O ι` is an `ι`-dimensional commutative formal group law over
`O`: a family of power series `F i` in two blocks of `ι` variables with `F(X,0) = X`,
`F(0,Y) = Y`, `F(X,Y) = F(Y,X)` and `F(F(X,Y),Z) = F(X,F(Y,Z))`, the substitutions being
Mathlib's formal `MvPowerSeries.subst`. This file sets up the structure and its foundational
API: the `HasSubst` witnesses for the axiom families, the differential (Jacobian) matrix at the
origin, and base change along a ring homomorphism.

## Main definitions
* `ChabautyColeman.FormalGroupLaw`: the structure of a formal group law.
* `ChabautyColeman.FormalGroupLaw.diffMatrix`: the Jacobian matrix `(∂ⱼ Fᵢ)(X, 0)`.
* `ChabautyColeman.FormalGroupLaw.map`: base change of a formal group law along `f : O →+* O'`.

## Main statements
* `ChabautyColeman.FormalGroupLaw.isUnit_det_diffMatrix`: the differential matrix is invertible.
* `ChabautyColeman.FormalGroupLaw.diffMatrix_map`: base change commutes with
  `ChabautyColeman.FormalGroupLaw.diffMatrix`.

Blueprint nodes: `def:fgl`, `def:fgl-diff`.
-/

@[expose] public section


open MvPowerSeries

namespace ChabautyColeman
/-! ### The associativity substitution families -/

section families

variable {O : Type*} [CommRing O] {ι : Type*}

/-- The substitution family embedding `F(X,Y)` into the first two of three blocks of
variables (for the left side of associativity). -/
noncomputable def assocLeftFam (F : ι → MvPowerSeries (ι ⊕ ι) O) :
    ι ⊕ ι → MvPowerSeries (ι ⊕ ι ⊕ ι) O :=
  Sum.elim
    (fun j ↦ MvPowerSeries.subst
      (Sum.elim (fun a ↦ X (Sum.inl a)) fun b ↦ X (Sum.inr (Sum.inl b))) (F j))
    fun j ↦ X (Sum.inr (Sum.inr j))

/-- The substitution family embedding `F(Y,Z)` into the last two of three blocks of
variables (for the right side of associativity). -/
noncomputable def assocRightFam (F : ι → MvPowerSeries (ι ⊕ ι) O) :
    ι ⊕ ι → MvPowerSeries (ι ⊕ ι ⊕ ι) O :=
  Sum.elim
    (fun j ↦ X (Sum.inl j))
    fun j ↦ MvPowerSeries.subst
      (Sum.elim (fun a ↦ X (Sum.inr (Sum.inl a))) fun b ↦ X (Sum.inr (Sum.inr b))) (F j)

@[simp]
lemma assocLeftFam_inl (F : ι → MvPowerSeries (ι ⊕ ι) O) (j : ι) :
    assocLeftFam F (.inl j) = MvPowerSeries.subst
      (Sum.elim (fun a ↦ X (Sum.inl a)) fun b ↦ X (Sum.inr (Sum.inl b))) (F j) :=
  rfl

@[simp]
lemma assocLeftFam_inr (F : ι → MvPowerSeries (ι ⊕ ι) O) (j : ι) :
    assocLeftFam F (.inr j) = X (Sum.inr (Sum.inr j)) :=
  rfl

@[simp]
lemma assocRightFam_inl (F : ι → MvPowerSeries (ι ⊕ ι) O) (j : ι) :
    assocRightFam F (.inl j) = X (Sum.inl j) :=
  rfl

@[simp]
lemma assocRightFam_inr (F : ι → MvPowerSeries (ι ⊕ ι) O) (j : ι) :
    assocRightFam F (.inr j) = MvPowerSeries.subst
      (Sum.elim (fun a ↦ X (Sum.inr (Sum.inl a))) fun b ↦ X (Sum.inr (Sum.inr b))) (F j) :=
  rfl

lemma hasSubst_emb12 :
    MvPowerSeries.HasSubst
      (Sum.elim (fun a : ι ↦ X (Sum.inl a)) (fun b : ι ↦ X (Sum.inr (Sum.inl b)))
        : ι ⊕ ι → MvPowerSeries (ι ⊕ ι ⊕ ι) O) :=
  (HasSubst.X.comp_injective Sum.inl_injective).sumElim
    (HasSubst.X.comp_injective (Sum.inr_injective.comp Sum.inl_injective))

lemma hasSubst_emb23 :
    MvPowerSeries.HasSubst
      (Sum.elim (fun a : ι ↦ X (Sum.inr (Sum.inl a))) (fun b : ι ↦ X (Sum.inr (Sum.inr b)))
        : ι ⊕ ι → MvPowerSeries (ι ⊕ ι ⊕ ι) O) :=
  (HasSubst.X.comp_injective (Sum.inr_injective.comp Sum.inl_injective)).sumElim
    (HasSubst.X.comp_injective (Sum.inr_injective.comp Sum.inr_injective))

lemma hasSubst_assocLeftFam [Finite ι] {F : ι → MvPowerSeries (ι ⊕ ι) O}
    (hF : ∀ i, constantCoeff (F i) = 0) : MvPowerSeries.HasSubst (assocLeftFam F) := by
  refine hasSubst_of_constantCoeff_zero ?_
  rintro (j | j)
  · exact constantCoeff_subst_eq_zero hasSubst_emb12 (by rintro (a | b) <;> simp) (hF j)
  · simp

lemma hasSubst_assocRightFam [Finite ι] {F : ι → MvPowerSeries (ι ⊕ ι) O}
    (hF : ∀ i, constantCoeff (F i) = 0) : MvPowerSeries.HasSubst (assocRightFam F) := by
  refine hasSubst_of_constantCoeff_zero ?_
  rintro (j | j)
  · simp
  · exact constantCoeff_subst_eq_zero hasSubst_emb23 (by rintro (a | b) <;> simp) (hF j)

variable {O' : Type*} [CommRing O']

theorem map_assocLeftFam (f : O →+* O') (F : ι → MvPowerSeries (ι ⊕ ι) O) (s : ι ⊕ ι) :
    MvPowerSeries.map f (assocLeftFam F s) =
      assocLeftFam (fun j ↦ MvPowerSeries.map f (F j)) s := by
  rcases s with j | j
  · rw [assocLeftFam_inl, assocLeftFam_inl, map_subst hasSubst_emb12]
    congr 1
    ext (a | b) : 1 <;> simp
  · simp

theorem map_assocRightFam (f : O →+* O') (F : ι → MvPowerSeries (ι ⊕ ι) O) (s : ι ⊕ ι) :
    MvPowerSeries.map f (assocRightFam F s) =
      assocRightFam (fun j ↦ MvPowerSeries.map f (F j)) s := by
  rcases s with j | j
  · simp
  · rw [assocRightFam_inr, assocRightFam_inr, map_subst hasSubst_emb23]
    congr 1
    ext (a | b) : 1 <;> simp

end families

variable (O : Type*) [CommRing O] (ι : Type*)

/-- An `ι`-dimensional commutative formal group law over `O`: a family of power series
`F i` in two blocks of `ι` variables (the blocks being the two summands of `ι ⊕ ι`),
with `F(X,0) = X`, `F(0,Y) = Y`, `F(X,Y) = F(Y,X)` and `F(F(X,Y),Z) = F(X,F(Y,Z))`. -/
@[ext]
structure FormalGroupLaw where
  /-- The underlying family of power series in the variables `X = inl`, `Y = inr`. -/
  F : ι → MvPowerSeries (ι ⊕ ι) O
  zero_constantCoeff : ∀ i, constantCoeff (F i) = 0
  add_zero' : ∀ i, MvPowerSeries.subst
    (Sum.elim MvPowerSeries.X fun _ ↦ 0 : ι ⊕ ι → MvPowerSeries ι O) (F i) =
    MvPowerSeries.X i
  zero_add' : ∀ i, MvPowerSeries.subst
    (Sum.elim (fun _ ↦ 0) MvPowerSeries.X : ι ⊕ ι → MvPowerSeries ι O) (F i) =
    MvPowerSeries.X i
  comm' : ∀ i, MvPowerSeries.subst (fun s ↦ MvPowerSeries.X s.swap) (F i) = F i
  assoc' : ∀ i, MvPowerSeries.subst (assocLeftFam F) (F i) =
    MvPowerSeries.subst (assocRightFam F) (F i)

namespace FormalGroupLaw

variable {O ι} (Φ : FormalGroupLaw O ι)

/-! ### `HasSubst` witnesses for the axiom substitutions -/

section hasSubst

variable [Finite ι]

-- `HasSubst` for the axiom families
lemma hasSubst_unitR :
    MvPowerSeries.HasSubst
      (Sum.elim MvPowerSeries.X (fun _ ↦ 0) : ι ⊕ ι → MvPowerSeries ι O) :=
  hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> simp)

lemma hasSubst_unitL :
    MvPowerSeries.HasSubst
      (Sum.elim (fun _ ↦ 0) MvPowerSeries.X : ι ⊕ ι → MvPowerSeries ι O) :=
  hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> simp)

lemma hasSubst_swap :
    MvPowerSeries.HasSubst
      (fun s : ι ⊕ ι ↦ (MvPowerSeries.X s.swap : MvPowerSeries (ι ⊕ ι) O)) :=
  hasSubst_of_constantCoeff_zero fun s ↦ by simp

end hasSubst

/-! ### The differential (Jacobian) matrix at the origin -/

section diffMatrix

/-- The Jacobian matrix `M(X) = (∂F/∂Y)(X, 0)` of a formal group law, with entries in
the power series ring in the `X`-block of variables. -/
noncomputable def diffMatrix : Matrix ι ι (MvPowerSeries ι O) :=
  Matrix.of fun i j ↦ MvPowerSeries.subst
    (Sum.elim MvPowerSeries.X fun _ ↦ 0 : ι ⊕ ι → MvPowerSeries ι O)
    (MvPowerSeries.pderiv (Sum.inr j) (Φ.F i))

variable [DecidableEq ι]

/-- The constant term of `ChabautyColeman.FormalGroupLaw.diffMatrix` is the identity matrix,
`(∂Fᵢ/∂Yⱼ)(0, 0) = δᵢⱼ`, by differentiation of the axiom `F(0, Y) = Y`. -/
theorem diffMatrix_map_constantCoeff [Finite ι] :
    Φ.diffMatrix.map (constantCoeff (R := O)) = 1 := by
  cases nonempty_fintype ι
  ext i j
  simpa [diffMatrix, Matrix.one_apply, pderiv_X, Pi.single_apply,
    constantCoeff_subst_of_constantCoeff_zero hasSubst_unitR, constantCoeff_pderiv_subst] using
    congr(constantCoeff (pderiv j $(Φ.zero_add' i)))

/-- The Jacobian matrix of a formal group law is invertible: its determinant is a unit. -/
theorem isUnit_det_diffMatrix [Fintype ι] : IsUnit Φ.diffMatrix.det := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, RingHom.map_det, RingHom.mapMatrix_apply,
    Φ.diffMatrix_map_constantCoeff, Matrix.det_one]
  exact isUnit_one

/-- The constant term of the inverse Jacobian matrix is the identity. -/
theorem diffMatrixInv_map_constantCoeff [Fintype ι] :
    Φ.diffMatrix⁻¹.map (constantCoeff (R := O)) = 1 := by
  have hNM : Φ.diffMatrix⁻¹ * Φ.diffMatrix = 1 :=
    Matrix.nonsing_inv_mul _ Φ.isUnit_det_diffMatrix
  have hmap := congrArg
    (fun A : Matrix ι ι (MvPowerSeries ι O) ↦ A.map (constantCoeff (R := O))) hNM
  simp only [Matrix.map_mul, Matrix.map_one (constantCoeff (R := O)) (map_zero _)
    (map_one _)] at hmap
  rw [Φ.diffMatrix_map_constantCoeff, mul_one] at hmap
  exact hmap

theorem constantCoeff_diffMatrix_apply [Finite ι] (i j : ι) :
    constantCoeff (Φ.diffMatrix i j) = if i = j then 1 else 0 := by
  simpa [Matrix.one_apply] using congr($Φ.diffMatrix_map_constantCoeff i j)

theorem constantCoeff_diffMatrixInv_apply [Fintype ι] (i j : ι) :
    constantCoeff (Φ.diffMatrix⁻¹ i j) = if i = j then 1 else 0 := by
  simpa [Matrix.one_apply] using congr($Φ.diffMatrixInv_map_constantCoeff i j)

end diffMatrix

/-! ### Base change along a ring homomorphism -/

section baseChange

variable {O' : Type*} [CommRing O']

section Finite

variable [Finite ι]

/-- Base change of a formal group law along a ring homomorphism `f : O →+* O'`: apply
`MvPowerSeries.map f` to each defining power series. -/
noncomputable def map (f : O →+* O') (Φ : FormalGroupLaw O ι) : FormalGroupLaw O' ι where
  F i := MvPowerSeries.map f (Φ.F i)
  zero_constantCoeff i := by simp [Φ.zero_constantCoeff i]
  add_zero' i := by
    rw [← map_X f, ← Φ.add_zero' i, map_subst hasSubst_unitR]
    congr 1
    ext (j | j) : 1 <;> simp
  zero_add' i := by
    rw [← map_X f, ← Φ.zero_add' i, map_subst hasSubst_unitL]
    congr 1
    ext (j | j) : 1 <;> simp
  comm' i := by
    simpa [map_subst hasSubst_swap] using congr(MvPowerSeries.map f $(Φ.comm' i))
  assoc' i := by
    simpa [map_subst (hasSubst_assocLeftFam Φ.zero_constantCoeff),
      map_subst (hasSubst_assocRightFam Φ.zero_constantCoeff), map_assocLeftFam,
      map_assocRightFam] using congr(MvPowerSeries.map f $(Φ.assoc' i))

@[simp]
theorem F_map (f : O →+* O') (i : ι) :
    (Φ.map f).F i = MvPowerSeries.map f (Φ.F i) := rfl

@[simp]
theorem map_id : Φ.map (RingHom.id O) = Φ := by
  ext i : 2
  simp

@[simp]
theorem map_map {O'' : Type*} [CommRing O''] (f : O →+* O') (g : O' →+* O'') :
    (Φ.map f).map g = Φ.map (g.comp f) := by
  ext i : 2
  simp

/-- The differential matrix commutes with base change. -/
theorem diffMatrix_map (f : O →+* O') :
    (Φ.map f).diffMatrix = Φ.diffMatrix.map (MvPowerSeries.map f) := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.map_apply]
  have hfam : (fun s ↦ MvPowerSeries.map f ((Sum.elim MvPowerSeries.X (fun _ ↦ 0)
        : ι ⊕ ι → MvPowerSeries ι O) s)) =
      (Sum.elim MvPowerSeries.X (fun _ ↦ 0) : ι ⊕ ι → MvPowerSeries ι O') := by
    funext s; rcases s with a | a <;> simp
  calc (Φ.map f).diffMatrix i j
      = MvPowerSeries.subst (Sum.elim MvPowerSeries.X (fun _ ↦ 0)
            : ι ⊕ ι → MvPowerSeries ι O')
          (MvPowerSeries.map f (pderiv (Sum.inr j) (Φ.F i))) := by
        rw [MvPowerSeries.map_pderiv]; rfl
    _ = MvPowerSeries.map f (MvPowerSeries.subst
          (Sum.elim MvPowerSeries.X (fun _ ↦ 0) : ι ⊕ ι → MvPowerSeries ι O)
          (pderiv (Sum.inr j) (Φ.F i))) := by
        rw [MvPowerSeries.map_subst hasSubst_unitR, hfam]
    _ = MvPowerSeries.map f (Φ.diffMatrix i j) := rfl

end Finite

variable [Fintype ι] [DecidableEq ι]

/-- The inverse differential matrix commutes with base change: in particular, base change
of an invertible differential matrix stays invertible. This is the integrality statement
for the invariant differential — the entries of `M⁻¹` are already defined over `O`. -/
theorem diffMatrixInv_map (f : O →+* O') :
    (Φ.map f).diffMatrix⁻¹ = Φ.diffMatrix⁻¹.map (MvPowerSeries.map f) := by
  refine Matrix.inv_eq_left_inv ?_
  rw [diffMatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul,
    Matrix.nonsing_inv_mul _ Φ.isUnit_det_diffMatrix, map_one]

end baseChange

end FormalGroupLaw

end ChabautyColeman

end

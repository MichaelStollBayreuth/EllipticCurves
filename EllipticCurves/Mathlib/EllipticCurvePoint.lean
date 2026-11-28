/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

public import Mathlib

/-!
# Points of Weierstrass curves over finite fields: decidability and finiteness

This file provides `Decidable` instances for the predicates `WeierstrassCurve.Affine.Equation`
and `WeierstrassCurve.Affine.Nonsingular` (over any commutative ring with decidable equality),
and deduces `Finite` and `Fintype` instances for the type `WeierstrassCurve.Affine.Point` of
nonsingular points of a Weierstrass curve over a finite ring, via Mathlib's
`WeierstrassCurve.Affine.nonsingularPointEquiv`.

The decision procedure goes through `equation_iff`/`nonsingular_iff`, so it evaluates the
Weierstrass polynomials directly in the base ring, with no `Polynomial` arithmetic involved.
Consequently, for a concrete curve over `ZMod p` the number of points is computable by `decide`:
`Fintype.card W.Point` enumerates the pairs in `ZMod p × ZMod p` and filters by the (decidable)
nonsingularity condition.

We also provide `WeierstrassCurve.Affine.Point.mapEquiv`, the group *isomorphism* on points
induced by an isomorphism of base fields (the equiv version of
`WeierstrassCurve.Affine.Point.map`); it transports point counts along residue-field
identifications such as `ℤ ⧸ (p) ≃+* ZMod p`.

Finally, two facts of the affine Weierstrass formulae over any commutative ring, for the
formal-group files: `WeierstrassCurve.Affine.nonsingular_iff_of_Y_eq_negY` (nonsingularity at a
`2`-torsion point) and the finite-difference identity
`WeierstrassCurve.Affine.Y_sub_negY_mul_Y_sub`.
-/

@[expose] public section

namespace WeierstrassCurve.Affine

variable {R : Type*} [CommRing R] {W' : Affine R}

instance instDecidableEquation [DecidableEq R] (x y : R) : Decidable (W'.Equation x y) :=
  decidable_of_iff _ (W'.equation_iff x y).symm

instance instDecidableNonsingular [DecidableEq R] (x y : R) : Decidable (W'.Nonsingular x y) :=
  decidable_of_iff _ (W'.nonsingular_iff x y).symm

instance [Finite R] : Finite W'.Point :=
  .of_equiv (Option {xy : R × R // W'.Nonsingular xy.1 xy.2}) (nonsingularPointEquiv W').symm

instance instFintypePoint [Fintype R] [DecidableEq R] : Fintype W'.Point :=
  .ofEquiv (Option {xy : R × R // W'.Nonsingular xy.1 xy.2}) (nonsingularPointEquiv W').symm

/-- At a point with `y = negY x y` (a `2`-torsion point), nonsingularity is the nonvanishing of
the partial derivative in `X`; the affine counterpart of
`WeierstrassCurve.Jacobian.nonsingular_iff_of_Y_eq_negY`. -/
lemma nonsingular_iff_of_Y_eq_negY {x y : R} (hy : y = W'.negY x y) :
    W'.Nonsingular x y ↔ W'.Equation x y ∧ W'.polynomialX.evalEval x y ≠ 0 := by
  have hy' : W'.polynomialY.evalEval x y = y - W'.negY x y := by
    rw [evalEval_polynomialY, negY]
    ring1
  rw [Nonsingular, hy', ← hy, sub_self, ne_self_iff_false, or_false]

/-- The finite-difference identity for the Weierstrass equation: for two points on `W'`, the
product `(y₁ - negY x₂ y₂) * (y₁ - y₂)` is divisible by `x₁ - x₂`, with an explicit cofactor. -/
lemma Y_sub_negY_mul_Y_sub {x₁ y₁ x₂ y₂ : R} (h₁ : W'.Equation x₁ y₁) (h₂ : W'.Equation x₂ y₂) :
    (y₁ - W'.negY x₂ y₂) * (y₁ - y₂) =
      (x₁ - x₂) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W'.a₂ * (x₁ + x₂) + W'.a₄ - W'.a₁ * y₁) := by
  rw [negY]
  linear_combination (W'.equation_iff x₁ y₁).mp h₁ - (W'.equation_iff x₂ y₂).mp h₂

namespace Point

variable {S F K : Type*} [CommRing S] [Field F] [Field K] [DecidableEq F] [DecidableEq K]
  [Algebra R S] [Algebra R F] [Algebra S F] [IsScalarTower R S F] [Algebra R K] [Algebra S K]
  [IsScalarTower R S K] (σ : F ≃ₐ[S] K)

/-- The group isomorphism on nonsingular points induced by an algebra isomorphism
`σ : F ≃ₐ[S] K`, where `W` is defined over a subring of a ring `S`, and `F` and `K` are field
extensions of `S`; the equiv version of `WeierstrassCurve.Affine.Point.map`. -/
noncomputable def mapEquiv : (W'⁄F).Point ≃+ (W'⁄K).Point where
  toFun := map (σ : F →ₐ[S] K)
  invFun := map (σ.symm : K →ₐ[S] F)
  map_add' := map_add _
  left_inv P := by
    cases P with
    | zero => rfl
    | some x y h =>
        rw [map_some, map_some, Point.some.injEq]
        exact ⟨σ.symm_apply_apply x, σ.symm_apply_apply y⟩
  right_inv P := by
    cases P with
    | zero => rfl
    | some x y h =>
        rw [map_some, map_some, Point.some.injEq]
        exact ⟨σ.apply_symm_apply x, σ.apply_symm_apply y⟩

@[simp] lemma coe_mapEquiv : ⇑(mapEquiv (W' := W') σ) = ⇑(map (W' := W') (σ : F →ₐ[S] K)) :=
  rfl

end Point

end WeierstrassCurve.Affine

end

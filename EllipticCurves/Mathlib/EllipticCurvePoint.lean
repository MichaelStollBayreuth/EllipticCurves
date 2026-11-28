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

Finally, facts of the affine Weierstrass formulae over any commutative ring, for the
formal-group files: `WeierstrassCurve.Affine.evalEval_polynomialY_eq_sub_negY` and
`WeierstrassCurve.Affine.nonsingular_iff_of_Y_eq_negY` (nonsingularity at a `2`-torsion point),
the finite-difference identity `WeierstrassCurve.Affine.Y_sub_negY_mul_Y_sub`, and the valuation
of `addX` at a non-integral slope, `WeierstrassCurve.Affine.valuation_addX_of_one_lt`, which
rests on `Valuation.map_sq_add_mul_add_of_one_lt`.
-/

@[expose] public section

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

/-- The partial derivative `W_Y` of a Weierstrass polynomial at `(x, y)` is `y - negY x y`. -/
lemma evalEval_polynomialY_eq_sub_negY (x y : R) :
    W'.polynomialY.evalEval x y = y - W'.negY x y := by
  rw [evalEval_polynomialY, negY]
  ring

/-- At a point with `y = negY x y` (a `2`-torsion point), nonsingularity is the nonvanishing of
the partial derivative in `X`; the affine counterpart of
`WeierstrassCurve.Jacobian.nonsingular_iff_of_Y_eq_negY`. -/
lemma nonsingular_iff_of_Y_eq_negY {x y : R} (hy : y = W'.negY x y) :
    W'.Nonsingular x y ↔ W'.Equation x y ∧ W'.polynomialX.evalEval x y ≠ 0 := by
  rw [Nonsingular, evalEval_polynomialY_eq_sub_negY, ← hy, sub_self, ne_self_iff_false, or_false]

/-- The finite-difference identity for the Weierstrass equation: for two points on `W'`, the
product `(y₁ - negY x₂ y₂) * (y₁ - y₂)` is divisible by `x₁ - x₂`, with an explicit cofactor. -/
lemma Y_sub_negY_mul_Y_sub {x₁ y₁ x₂ y₂ : R} (h₁ : W'.Equation x₁ y₁) (h₂ : W'.Equation x₂ y₂) :
    (y₁ - W'.negY x₂ y₂) * (y₁ - y₂) =
      (x₁ - x₂) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W'.a₂ * (x₁ + x₂) + W'.a₄ - W'.a₁ * y₁) := by
  rw [negY]
  linear_combination (W'.equation_iff x₁ y₁).mp h₁ - (W'.equation_iff x₂ y₂).mp h₂

/-- In the addition formula `x₃ = ℓ² + a₁ℓ - a₂ - x₁ - x₂` the term `ℓ²` dominates when the
slope `ℓ` is non-integral and `a₁`, `a₂`, `x₁`, `x₂` are integral for a valuation `v`. -/
theorem valuation_addX_of_one_lt {Γ₀ : Type*} [LinearOrderedCommMonoidWithZero Γ₀]
    {v : Valuation R Γ₀} {x₁ x₂ ℓ : R} (ha₁ : v W'.a₁ ≤ 1) (ha₂ : v W'.a₂ ≤ 1)
    (hx₁ : v x₁ ≤ 1) (hx₂ : v x₂ ≤ 1) (hℓ : 1 < v ℓ) :
    v (W'.addX x₁ x₂ ℓ) = v ℓ ^ 2 := by
  rw [addX, sub_sub, sub_sub, sub_eq_add_neg]
  exact v.map_sq_add_mul_add_of_one_lt ha₁
    ((v.map_neg _).trans_le (v.map_add_le ha₂ (v.map_add_le hx₁ hx₂))) hℓ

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

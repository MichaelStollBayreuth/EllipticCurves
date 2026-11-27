/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

public import EllipticCurves.WeierstrassFormalGroup.Eval
import all EllipticCurves.WeierstrassFormalGroup.Eval

/-!
# Valuation estimates for the integral model of a Weierstrass curve

This file specializes the formal-group evaluation layer to `O = 𝒪_v` (the valuation ring of an
adic completion) and collects the technical estimates on which the geometric results rest: the
valuation-integrality bookkeeping for the coordinates and coefficients of an integral model, the
parameter-level vanishing of torsion in the kernel of reduction (`points_eq_zero_of_nsmul_*`, via
the scaled formal logarithm), and the compactness and finite-quotient facts used downstream for
the finite-index statements.
-/

@[expose] public section

open ChabautyColeman IsLocalRing MvPowerSeries
open scoped MvPowerSeries.WithPiTopology

namespace WeierstrassCurve.Affine

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing WithZero

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {v : HeightOneSpectrum R} {W : Affine (v.adicCompletion K)}
  {W₀ : WeierstrassCurve (v.adicCompletionIntegers K)}
  (hW : W₀.map (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) = W)
  {t : v.adicCompletionIntegers K}

private lemma algebraMap_eq_coe (x : v.adicCompletionIntegers K) :
    algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) x =
      (x : v.adicCompletion K) := rfl

private lemma valued_coe_le_one (x : v.adicCompletionIntegers K) :
    Valued.v ((x : v.adicCompletionIntegers K) : v.adicCompletion K) ≤ 1 := x.prop

/-- The valuation of (the coercion of) a unit of `𝒪_v` is `1`. -/
private lemma valued_coe_isUnit {a : v.adicCompletionIntegers K} (ha : IsUnit a) :
    Valued.v ((a : v.adicCompletionIntegers K) : v.adicCompletion K) = 1 :=
  (Valuation.integer.integers (Valued.v)).isUnit_iff_valuation_eq_one.mp ha

/-- Membership in the maximal ideal of `𝒪_v` is the valuation bound `exp (-1)`. -/
private lemma mem_maximalIdeal_iff {x : v.adicCompletionIntegers K} :
    x ∈ maximalIdeal (v.adicCompletionIntegers K) ↔
      Valued.v ((x : v.adicCompletionIntegers K) : v.adicCompletion K) ≤ exp (-1 : ℤ) := by
  have h := mem_maximalIdeal_pow_iff (K := K) (x := x) (n := 1)
  rwa [pow_one] at h

/-- An element within distance `exp (-n)` of an integral element is integral. -/
private lemma valued_le_one_of_sub {a b : v.adicCompletion K} {n : ℕ}
    (h : Valued.v (a - b) ≤ exp (-(n : ℤ))) (hb : Valued.v b ≤ 1) : Valued.v a ≤ 1 := by
  rw [show a = (a - b) + b by ring]
  refine le_trans (Valued.v.map_add _ _) (max_le (h.trans ?_) hb)
  rw [← exp_zero, exp_le_exp]
  lia

private lemma coe_wEval_ne_zero {t : v.adicCompletionIntegers K}
    (hm : t ∈ maximalIdeal (v.adicCompletionIntegers K)) (h0 : t ≠ 0) :
    ((W₀.wEval t : v.adicCompletionIntegers K) : v.adicCompletion K) ≠ 0 := by
  simp only [ne_eq, ZeroMemClass.coe_eq_zero]
  exact W₀.wEval_ne_zero hm h0

private lemma coe_duEval_ne_zero {t : v.adicCompletionIntegers K}
    (hm : t ∈ maximalIdeal (v.adicCompletionIntegers K)) :
    ((W₀.duEval t : v.adicCompletionIntegers K) : v.adicCompletion K) ≠ 0 := by
  simp only [ne_eq, ZeroMemClass.coe_eq_zero]
  exact (W₀.isUnit_duEval hm).ne_zero

private lemma valued_lhs_eq_rhs {x y : v.adicCompletion K} (hxy : W.Equation x y) :
    Valued.v (y ^ 2 + (W.a₁ * x * y + W.a₃ * y)) =
      Valued.v (x ^ 3 + (W.a₂ * x ^ 2 + (W.a₄ * x + W.a₆))) :=
  congrArg Valued.v (by linear_combination (W.equation_iff x y).mp hxy)

private lemma coe_iotaEval_eq {t : v.adicCompletionIntegers K}
    (hm : t ∈ maximalIdeal (v.adicCompletionIntegers K)) :
    ((W₀.iotaEval t : v.adicCompletionIntegers K) : v.adicCompletion K) =
      -((t : v.adicCompletion K) *
        ((W₀.duEval t : v.adicCompletionIntegers K) : v.adicCompletion K)) := by
  have h := congrArg (fun a : v.adicCompletionIntegers K ↦ (a : v.adicCompletion K))
    (W₀.iotaEval_eq hm)
  push_cast at h
  exact h

private lemma coe_wEval_iotaEval {t : v.adicCompletionIntegers K}
    (hm : t ∈ maximalIdeal (v.adicCompletionIntegers K)) :
    ((W₀.wEval (W₀.iotaEval t) : v.adicCompletionIntegers K) : v.adicCompletion K) =
      -(((W₀.wEval t : v.adicCompletionIntegers K) : v.adicCompletion K) *
        ((W₀.duEval t : v.adicCompletionIntegers K) : v.adicCompletion K)) := by
  have h := congrArg (fun a : v.adicCompletionIntegers K ↦ (a : v.adicCompletion K))
    (W₀.wEval_iotaEval hm)
  push_cast at h
  exact h

private lemma coe_uEval_mul_duEval {t : v.adicCompletionIntegers K}
    (hm : t ∈ maximalIdeal (v.adicCompletionIntegers K)) :
    ((W₀.uEval t : v.adicCompletionIntegers K) : v.adicCompletion K) *
      ((W₀.duEval t : v.adicCompletionIntegers K) : v.adicCompletion K) = 1 := by
  have h := congrArg (fun a : v.adicCompletionIntegers K ↦ (a : v.adicCompletion K))
    (W₀.uEval_mul_duEval hm)
  push_cast at h
  exact h

section

include hW

private lemma coe_a₁ : ((W₀.a₁ : v.adicCompletionIntegers K) : v.adicCompletion K) = W.a₁ := by
  rw [← hW, WeierstrassCurve.map_a₁, algebraMap_eq_coe]

private lemma coe_a₂ : ((W₀.a₂ : v.adicCompletionIntegers K) : v.adicCompletion K) = W.a₂ := by
  rw [← hW, WeierstrassCurve.map_a₂, algebraMap_eq_coe]

private lemma coe_a₃ : ((W₀.a₃ : v.adicCompletionIntegers K) : v.adicCompletion K) = W.a₃ := by
  rw [← hW, WeierstrassCurve.map_a₃, algebraMap_eq_coe]

private lemma coe_a₄ : ((W₀.a₄ : v.adicCompletionIntegers K) : v.adicCompletion K) = W.a₄ := by
  rw [← hW, WeierstrassCurve.map_a₄, algebraMap_eq_coe]

private lemma coe_a₆ : ((W₀.a₆ : v.adicCompletionIntegers K) : v.adicCompletion K) = W.a₆ := by
  rw [← hW, WeierstrassCurve.map_a₆, algebraMap_eq_coe]

lemma valued_a₁ : Valued.v W.a₁ ≤ 1 := coe_a₁ hW ▸ valued_coe_le_one W₀.a₁
lemma valued_a₂ : Valued.v W.a₂ ≤ 1 := coe_a₂ hW ▸ valued_coe_le_one W₀.a₂
lemma valued_a₃ : Valued.v W.a₃ ≤ 1 := coe_a₃ hW ▸ valued_coe_le_one W₀.a₃
lemma valued_a₄ : Valued.v W.a₄ ≤ 1 := coe_a₄ hW ▸ valued_coe_le_one W₀.a₄
private lemma valued_a₆ : Valued.v W.a₆ ≤ 1 := coe_a₆ hW ▸ valued_coe_le_one W₀.a₆

/-- For `v(x) > 1`, the right-hand side of the Weierstrass equation has valuation `v(x)³`. -/
private lemma valued_rhs_eq {x : v.adicCompletion K} (hA1 : 1 < Valued.v x) :
    Valued.v (x ^ 3 + (W.a₂ * x ^ 2 + (W.a₄ * x + W.a₆))) = Valued.v x ^ 3 := by
  set A := Valued.v x
  have h1 : Valued.v (W.a₂ * x ^ 2) ≤ A ^ 2 := by
    rw [map_mul, map_pow]
    exact (mul_le_mul' (valued_a₂ hW) le_rfl).trans_eq (one_mul _)
  have h2 : Valued.v (W.a₄ * x) ≤ A ^ 2 := by
    rw [map_mul]
    exact ((mul_le_mul' (valued_a₄ hW) le_rfl).trans_eq (one_mul _)).trans
      (le_self_pow hA1.le (by lia))
  have h3 : Valued.v W.a₆ ≤ A ^ 2 :=
    (valued_a₆ hW).trans (hA1.le.trans (le_self_pow hA1.le (by lia)))
  have hlow : Valued.v (W.a₂ * x ^ 2 + (W.a₄ * x + W.a₆)) < A ^ 3 :=
    lt_of_le_of_lt ((Valued.v.map_add _ _).trans
      (max_le h1 ((Valued.v.map_add _ _).trans (max_le h2 h3))))
      (pow_lt_pow_right₀ hA1 (by lia))
  rw [Valuation.map_add_eq_of_lt_left _ (by rw [map_pow]; exact hlow), map_pow]

/-- For integral `x`, the right-hand side of the Weierstrass equation is integral. -/
private lemma valued_rhs_le {x : v.adicCompletion K} (hA1 : Valued.v x ≤ 1) :
    Valued.v (x ^ 3 + (W.a₂ * x ^ 2 + (W.a₄ * x + W.a₆))) ≤ 1 := by
  refine le_trans (Valued.v.map_add _ _) (max_le ?_ (le_trans (Valued.v.map_add _ _)
    (max_le ?_ (le_trans (Valued.v.map_add _ _) (max_le ?_ (valued_a₆ hW))))))
  · rw [map_pow]
    exact pow_le_one' hA1 3
  · rw [map_mul, map_pow]
    exact mul_le_one' (valued_a₂ hW) (pow_le_one' hA1 2)
  · rw [map_mul]
    exact mul_le_one' (valued_a₄ hW) hA1

/-- When `v(y)` dominates `v(x)` and exceeds `1`, the left-hand side of the Weierstrass
equation has valuation `v(y)²`. -/
private lemma valued_lhs_eq {x y : v.adicCompletion K} (hAB : Valued.v x < Valued.v y)
    (hB1 : 1 < Valued.v y) :
    Valued.v (y ^ 2 + (W.a₁ * x * y + W.a₃ * y)) = Valued.v y ^ 2 := by
  set B := Valued.v y
  have h2 : Valued.v (W.a₁ * x * y) < B ^ 2 := by
    rw [map_mul, map_mul]
    calc Valued.v W.a₁ * Valued.v x * B ≤ 1 * Valued.v x * B :=
        mul_le_mul' (mul_le_mul' (valued_a₁ hW) le_rfl) le_rfl
      _ = Valued.v x * B := by rw [one_mul]
      _ < B * B := mul_lt_mul_of_pos_right hAB (zero_lt_one.trans hB1)
      _ = B ^ 2 := (sq B).symm
  have h3 : Valued.v (W.a₃ * y) < B ^ 2 := by
    rw [map_mul]
    calc Valued.v W.a₃ * B ≤ 1 * B := mul_le_mul' (valued_a₃ hW) le_rfl
      _ = B ^ 1 := by rw [one_mul, pow_one]
      _ < B ^ 2 := pow_lt_pow_right₀ hB1 (by lia)
  rw [Valuation.map_add_eq_of_lt_left _
    (by rw [map_pow]; exact lt_of_le_of_lt (Valued.v.map_add _ _) (max_lt h2 h3)), map_pow]

/-- A common bound `C ≥ 1` on `v(x)` and `v(y)` bounds the left-hand side of the
Weierstrass equation by `C²`. -/
private lemma valued_lhs_le {x y : v.adicCompletion K} {C : ℤᵐ⁰} (hxC : Valued.v x ≤ C)
    (hyC : Valued.v y ≤ C) (h1C : 1 ≤ C) :
    Valued.v (y ^ 2 + (W.a₁ * x * y + W.a₃ * y)) ≤ C ^ 2 := by
  refine le_trans (Valued.v.map_add _ _) (max_le ?_ (le_trans (Valued.v.map_add _ _)
    (max_le ?_ ?_)))
  · rw [map_pow]
    exact pow_le_pow_left' hyC 2
  · rw [map_mul, map_mul]
    calc Valued.v W.a₁ * Valued.v x * Valued.v y ≤ 1 * C * C :=
        mul_le_mul' (mul_le_mul' (valued_a₁ hW) hxC) hyC
      _ = C ^ 2 := by rw [one_mul, sq]
  · rw [map_mul]
    calc Valued.v W.a₃ * Valued.v y ≤ 1 * C := mul_le_mul' (valued_a₃ hW) hyC
      _ = C := one_mul C
      _ ≤ C ^ 2 := le_self_pow h1C (by lia)

-- lint: allow omit: helper inside a section that includes hW
omit hW in
/-- In `Mᵐ⁰`, a `k`-th power is `exp n` only for a multiple `n` of `k`. -/
lemma _root_.WithZero.pow_ne_exp_of_not_dvd {M : Type*} [Semiring M] {b : Mᵐ⁰} {k : ℕ} {n : M}
    (h : ¬ (k : M) ∣ n) : b ^ k ≠ exp n :=
  fun hb ↦ h ⟨_, by simpa [nsmul_eq_mul] using congr(log $hb).symm⟩

/-- No point on the curve has `v(x) = exp 1`: an `x`-pole has even order. -/
private lemma valued_ne_exp_one {x y : v.adicCompletion K} (hxy : W.Equation x y) :
    Valued.v x ≠ exp (1 : ℤ) := by
  intro hA1
  have hRHS : Valued.v (x ^ 3 + (W.a₂ * x ^ 2 + (W.a₄ * x + W.a₆))) = exp (3 : ℤ) := by
    simp [valued_rhs_eq hW (hA1 ▸ one_lt_exp_iff.mpr one_pos), hA1]
  rcases le_or_gt (Valued.v y) (exp 1) with hB1 | hB1
  · -- `v(y) ≤ exp 1` bounds the left-hand side by `exp 2 < exp 3`
    simpa [valued_lhs_eq_rhs hxy, hRHS] using
      valued_lhs_le hW hA1.le hB1 (one_le_exp_iff.mpr zero_le_one)
  · -- `v(y) > exp 1` gives `v(y)² = exp 3`, impossible by parity
    exact pow_ne_exp_of_not_dvd (by decide) <| (valued_lhs_eq hW (hA1.trans_lt hB1)
      ((one_lt_exp_iff.mpr one_pos).trans hB1)).symm.trans ((valued_lhs_eq_rhs hxy).trans hRHS)

/-- On an affine point with `v(x) > 1`, the valuations satisfy `v(y)² = v(x)³`: otherwise
`v(y) ≤ v(x)` and the left-hand side of the equation would be bounded by `v(x)² < v(x)³`. -/
private lemma valued_sq_eq_pow_three {x y : v.adicCompletion K} (hxy : W.Equation x y)
    (hx : 1 < Valued.v x) :
    Valued.v y ^ 2 = Valued.v x ^ 3 := by
  have hval := valued_lhs_eq_rhs hxy
  have hRHS := valued_rhs_eq hW hx
  have hlt : Valued.v x < Valued.v y := lt_of_not_ge fun hle ↦
    (pow_lt_pow_right₀ hx (by lia)).not_ge (hRHS ▸ hval ▸ valued_lhs_le hW le_rfl hle hx.le)
  rw [← valued_lhs_eq hW hlt (hx.trans hlt), hval, hRHS]

/-- On an affine point of the kernel of reduction, `v(y)² = v(x)³`; in particular `y ≠ 0`,
and the parameter `-x/y` and the value `-1/y` lie in the maximal ideal. -/
private lemma valued_of_mem {x y : v.adicCompletion K} (hxy : W.Equation x y)
    (hx : exp (2 : ℤ) ≤ Valued.v x) :
    y ≠ 0 ∧ Valued.v (-x / y) ≤ exp (-1 : ℤ) ∧ Valued.v (-1 / y) ≤ exp (-1 : ℤ) := by
  have h := valued_sq_eq_pow_three hW hxy ((one_lt_exp_iff.mpr two_pos).trans_le hx)
  have hx0 : Valued.v x ≠ 0 := (exp_pos.trans_le hx).ne'
  have hy0 : Valued.v y ≠ 0 := fun h0 ↦ pow_ne_zero 3 hx0 (by simp [← h, h0])
  have hlog : 2 * log (Valued.v y) = 3 * log (Valued.v x) := by simpa [log_pow] using congr(log $h)
  have h2 := le_log_of_exp_le hx
  refine ⟨Valued.v.ne_zero_iff.mp hy0, ?_, ?_⟩
  · rw [map_div₀, Valuation.map_neg, ← exp_log hx0, ← exp_log hy0, ← exp_sub, exp_le_exp]
    lia
  · rw [map_div₀, Valuation.map_neg, map_one, ← exp_log hy0, ← exp_zero, ← exp_sub, exp_le_exp]
    lia

/-- An affine point outside the kernel of reduction has integral coordinates: the only
poles on a Weierstrass curve with integral coefficients have even order at `x`. -/
lemma integral_of_not_mem {x y : v.adicCompletion K} (hxy : W.Equation x y)
    (hx : ¬ exp (2 : ℤ) ≤ Valued.v x) :
    Valued.v x ≤ 1 ∧ Valued.v y ≤ 1 := by
  have hA1 : Valued.v x ≤ 1 := by
    rcases eq_or_ne (Valued.v x) 0 with h0 | h0
    · exact h0 ▸ zero_le
    · obtain ⟨a, ha⟩ : ∃ a : ℤ, Valued.v x = exp a := ⟨_, (exp_log h0).symm⟩
      have ha1 : a ≤ 1 := by
        by_contra hlt
        exact hx (ha ▸ exp_le_exp.mpr (by lia))
      rcases eq_or_lt_of_le ha1 with h1 | h1
      · exact absurd (by rw [ha, h1]) (valued_ne_exp_one hW hxy)
      · rw [ha, ← exp_zero, exp_le_exp]
        lia
  refine ⟨hA1, ?_⟩
  by_contra hB1
  push Not at hB1
  have h := valued_rhs_le hW hA1
  rw [← valued_lhs_eq_rhs hxy, valued_lhs_eq hW (hA1.trans_lt hB1) hB1] at h
  exact absurd h (not_le.mpr (one_lt_pow₀ hB1 (by lia)))

/-- The coerced Weierstrass fixed-point equation for the value of `w`. -/
private lemma coe_wEval_eq {t : v.adicCompletionIntegers K}
    (hm : t ∈ maximalIdeal (v.adicCompletionIntegers K)) :
    ((W₀.wEval t : v.adicCompletionIntegers K) : v.adicCompletion K) =
      (t : v.adicCompletion K) ^ 3 +
        W.a₁ * t * ((W₀.wEval t : v.adicCompletionIntegers K) : v.adicCompletion K) +
        W.a₂ * (t : v.adicCompletion K) ^ 2 *
          ((W₀.wEval t : v.adicCompletionIntegers K) : v.adicCompletion K) +
        W.a₃ * ((W₀.wEval t : v.adicCompletionIntegers K) : v.adicCompletion K) ^ 2 +
        W.a₄ * t * ((W₀.wEval t : v.adicCompletionIntegers K) : v.adicCompletion K) ^ 2 +
        W.a₆ * ((W₀.wEval t : v.adicCompletionIntegers K) : v.adicCompletion K) ^ 3 := by
  have h := congrArg (fun a : v.adicCompletionIntegers K ↦ (a : v.adicCompletion K))
    (W₀.wEval_eq hm)
  rw [wPoly] at h
  push_cast at h
  rw [coe_a₁ hW, coe_a₂ hW, coe_a₃ hW, coe_a₄ hW, coe_a₆ hW] at h
  exact h

/-- The coerced form of the evaluated `u`-series. -/
private lemma coe_uEval_eq {t : v.adicCompletionIntegers K}
    (hm : t ∈ maximalIdeal (v.adicCompletionIntegers K)) :
    ((W₀.uEval t : v.adicCompletionIntegers K) : v.adicCompletion K) =
      1 - W.a₁ * t - W.a₃ *
        ((W₀.wEval t : v.adicCompletionIntegers K) : v.adicCompletion K) := by
  have h := congrArg (fun a : v.adicCompletionIntegers K ↦ (a : v.adicCompletion K))
    (W₀.uEval_eq hm)
  push_cast at h
  rw [coe_a₁ hW, coe_a₃ hW] at h
  exact h

/-- The coerced chord-cubic leading coefficient does not vanish. -/
private lemma coe_chordCoeff_ne_zero {Λ : v.adicCompletionIntegers K}
    (hΛ : Λ ∈ maximalIdeal (v.adicCompletionIntegers K)) :
    (1 : v.adicCompletion K) +
      W.a₂ * ((Λ : v.adicCompletionIntegers K) : v.adicCompletion K) +
      W.a₄ * ((Λ : v.adicCompletionIntegers K) : v.adicCompletion K) ^ 2 +
      W.a₆ * ((Λ : v.adicCompletionIntegers K) : v.adicCompletion K) ^ 3 ≠ 0 := by
  intro hc
  apply (W₀.isUnit_chordCoeff hΛ).ne_zero
  refine Subtype.coe_injective ?_
  push_cast
  rw [coe_a₂ hW, coe_a₄ hW, coe_a₆ hW]
  exact hc

/-- Near a `2`-torsion base point `(x₀, y₀)`, the second factor of the finite-difference
identity `(y - negY x₀ y₀) * (y - y₀) = (x - x₀) * (…)` is congruent to the negative of the
partial derivative in `x` at the base point, hence has the same valuation `exp c`. -/
private lemma valued_num_of_two_torsion {x₀ y₀ x y : v.adicCompletion K} {c : ℤ} {s : ℕ}
    (hx₀ : Valued.v x₀ ≤ 1)
    (hc : Valued.v (W.a₁ * y₀ - (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄)) = exp c)
    (hsc : 1 - c ≤ (s : ℤ)) (hx : Valued.v (x - x₀) ≤ exp (-(s : ℤ)))
    (hy : Valued.v (y - y₀) ≤ exp (-(s : ℤ))) :
    Valued.v (x ^ 2 + x * x₀ + x₀ ^ 2 + W.a₂ * (x + x₀) + W.a₄ - W.a₁ * y) = exp c := by
  rw [← hc, ← Valuation.map_neg]
  refine Valuation.map_eq_of_sub_lt _ ((?_ : _ ≤ exp (-(s : ℤ))).trans_lt ?_)
  · rw [show _ - _ = W.a₁ * (y - y₀) - (x - x₀) * (x + 2 * x₀ + W.a₂) by ring]
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [map_mul]
      exact mul_le_of_le_one_of_le (valued_a₁ hW) hy
    · rw [map_mul]
      refine mul_le_of_le_of_le_one hx (Valuation.map_add_le _ (Valuation.map_add_le _
        (valued_le_one_of_sub hx hx₀) ?_) (valued_a₂ hW))
      rw [map_mul]
      exact mul_le_one' (valued_coe_le_one 2) hx₀
  · rw [hc, exp_lt_exp]
    lia

end

/-- Lower bound for the valuation of the chord slope towards the negative of the base
point, from the product form of the numerator valuation supplied by the finite-difference
identity. -/
private lemma exp_one_le_valued_slope {x₀ y₀ x y : v.adicCompletion K} {c : ℤ} {s : ℕ}
    (hxx : x ≠ x₀) (hsc : 1 - c ≤ (s : ℤ)) (hy : Valued.v (y - y₀) ≤ exp (-(s : ℤ)))
    (hprod : Valued.v (y - W.negY x₀ y₀) * Valued.v (y - y₀) = Valued.v (x - x₀) * exp c) :
    exp (1 : ℤ) ≤ Valued.v ((y - W.negY x₀ y₀) / (x - x₀)) := by
  obtain ⟨dx, hdx⟩ : ∃ dx : ℤ, Valued.v (x - x₀) = exp dx :=
    ⟨_, (exp_log (by simpa using sub_ne_zero.mpr hxx)).symm⟩
  obtain ⟨dy, hdy⟩ : ∃ dy : ℤ, Valued.v (y - y₀) = exp dy := by
    refine ⟨_, (exp_log fun h0 ↦ ?_).symm⟩
    rw [h0, mul_zero, hdx] at hprod
    exact mul_ne_zero exp_ne_zero exp_ne_zero hprod.symm
  obtain ⟨nv, hnv⟩ : ∃ nv : ℤ, Valued.v (y - W.negY x₀ y₀) = exp nv := by
    refine ⟨_, (exp_log fun h0 ↦ ?_).symm⟩
    rw [h0, zero_mul, hdx] at hprod
    exact mul_ne_zero exp_ne_zero exp_ne_zero hprod.symm
  rw [hnv, hdy, hdx, ← exp_add, ← exp_add, exp_inj] at hprod
  have hdy' : dy ≤ -(s : ℤ) := by rwa [hdy, exp_le_exp] at hy
  rw [map_div₀, hnv, hdx, ← exp_sub, exp_le_exp]
  lia

/-- The formal inverse preserves the valuation of the parameter. -/
private lemma valued_iotaEval {t : v.adicCompletionIntegers K}
    (hm : t ∈ maximalIdeal (v.adicCompletionIntegers K)) :
    Valued.v ((W₀.iotaEval t : v.adicCompletionIntegers K) : v.adicCompletion K) =
      Valued.v (t : v.adicCompletion K) := by
  rw [coe_iotaEval_eq hm, Valuation.map_neg, map_mul,
    valued_coe_isUnit (W₀.isUnit_duEval hm), mul_one]

private lemma ne_of_valued_lt {a b : v.adicCompletionIntegers K}
    (h : Valued.v (a : v.adicCompletion K) < Valued.v (b : v.adicCompletion K)) : a ≠ b :=
  fun he ↦ h.ne (by rw [he])

/-- A parameter of valuation smaller than that of `2` is not its own formal inverse. -/
private lemma ne_iotaEval_self {s : v.adicCompletionIntegers K}
    (hsm : s ∈ maximalIdeal (v.adicCompletionIntegers K)) (hs0 : s ≠ 0)
    (h2 : Valued.v (s : v.adicCompletion K) <
      Valued.v ((2 : v.adicCompletionIntegers K) : v.adicCompletion K)) :
    s ≠ W₀.iotaEval s := by
  intro h
  have hw : s ∣ W₀.wEval s :=
    W₀.wEval_eq_cube_mul hsm ▸ dvd_mul_of_dvd_left (dvd_pow_self s three_ne_zero) _
  have hs2 : s ∣ 2 := W₀.eq_two_of_iotaEval_self hsm hs0 h ▸
    dvd_add (dvd_mul_left s _) (dvd_mul_of_dvd_right hw _)
  exact ((Valuation.integer.integers Valued.v).le_of_dvd hs2).not_gt h2

/-- An auxiliary parameter in `𝔪` avoiding a given nonzero parameter, its formal inverse,
and its own formal inverse: any high enough power of a uniformizer works. -/
private lemma exists_aux_param [CharZero K] {t : v.adicCompletionIntegers K}
    (hm : t ∈ maximalIdeal (v.adicCompletionIntegers K)) (h0 : t ≠ 0) :
    ∃ s : v.adicCompletionIntegers K, s ∈ maximalIdeal (v.adicCompletionIntegers K) ∧
      s ≠ 0 ∧ s ≠ t ∧ s ≠ W₀.iotaEval t ∧ s ≠ W₀.iotaEval s := by
  have : CharZero (v.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
  have ht1 : Valued.v (t : v.adicCompletion K) < 1 :=
    (mem_maximalIdeal_iff.mp hm).trans_lt (by simp)
  have ht0 : 0 < Valued.v (t : v.adicCompletion K) := pos_iff_ne_zero.mpr (by simpa using h0)
  -- `s = 2 * t ^ 2` has smaller valuation than `t` and than `2`
  have hsv : Valued.v ((2 * t ^ 2 : v.adicCompletionIntegers K) : v.adicCompletion K) =
      Valued.v ((2 : v.adicCompletionIntegers K) : v.adicCompletion K) *
        Valued.v (t : v.adicCompletion K) ^ 2 := by simp
  have hst : Valued.v ((2 * t ^ 2 : v.adicCompletionIntegers K) : v.adicCompletion K) <
      Valued.v (t : v.adicCompletion K) :=
    hsv ▸ (mul_le_of_le_one_left' (valued_coe_le_one 2)).trans_lt
      (pow_lt_self_of_lt_one₀ ht0 ht1 one_lt_two)
  have hsm := Ideal.mul_mem_left _ 2 (Ideal.pow_mem_of_mem _ hm 2 two_pos)
  have hs0 : 2 * t ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 h0)
  refine ⟨_, hsm, hs0, ne_of_valued_lt hst, ne_of_valued_lt (valued_iotaEval hm ▸ hst),
    ne_iotaEval_self hsm hs0 (hsv ▸ mul_lt_of_lt_one_right (pos_iff_ne_zero.mpr (by simp))
      (pow_lt_one₀ zero_le ht1 two_ne_zero))⟩

private lemma ne_of_coe_ne {z z' : W₀.formalGroupLaw.Points}
    (h : (z () : v.adicCompletionIntegers K) ≠ (z' () : v.adicCompletionIntegers K)) :
    z ≠ z' :=
  fun h' ↦ h (congrArg (fun w ↦ (w () : v.adicCompletionIntegers K)) h')

/-- An auxiliary point of the formal group avoiding a given nonzero point `z`, its formal
inverse, and its own formal inverse (so that all sums involved in doubling `z` are chord
cases). -/
private lemma exists_aux_point [CharZero K] {z : W₀.formalGroupLaw.Points}
    (h0 : (z () : v.adicCompletionIntegers K) ≠ 0) :
    ∃ u : W₀.formalGroupLaw.Points, (u () : v.adicCompletionIntegers K) ≠ 0 ∧
      u ≠ z ∧ u ≠ W₀.negPoint z ∧ W₀.negPoint u ≠ z ∧ W₀.negPoint u ≠ W₀.negPoint z ∧
      (u () : v.adicCompletionIntegers K) ≠ W₀.iotaEval (u ()) := by
  obtain ⟨s, hsm, hs0, hst, hsιt, hsιs⟩ := exists_aux_param (z ()).prop h0
  -- naming the point gives it the type `Points` syntactically, so `rw` can pass through
  -- `negPoint u` (a term of type `Unit → maximalIdeal _` is only defeq to `Points`)
  set u : W₀.formalGroupLaw.Points := fun _ ↦ ⟨s, hsm⟩
  refine ⟨u, hs0, ne_of_coe_ne hst, ne_of_coe_ne ?_, ne_of_coe_ne ?_, ne_of_coe_ne ?_, hsιs⟩
  · rw [W₀.negPoint_apply_coe]
    exact hsιt
  · rw [W₀.negPoint_apply_coe]
    exact fun h ↦ hsιt ((W₀.iotaEval_iotaEval hsm).symm.trans (congrArg _ h))
  · rw [W₀.negPoint_apply_coe, W₀.negPoint_apply_coe]
    exact fun h ↦ hst (((W₀.iotaEval_iotaEval hsm).symm.trans (congrArg _ h)).trans
      (W₀.iotaEval_iotaEval (z ()).prop))

/-- The valuation of the `x`-coordinate `t/w(t)` is `v(t)⁻²`. -/
theorem valued_formalPoint_x
    (ht : t ∈ maximalIdeal (v.adicCompletionIntegers K)) (ht0 : t ≠ 0) :
    Valued.v ((t : v.adicCompletion K) / (W₀.wEval t : v.adicCompletion K)) =
      (Valued.v (t : v.adicCompletion K))⁻¹ ^ 2 := by
  have hvE : Valued.v ((W₀.vEval t : v.adicCompletionIntegers K) : v.adicCompletion K) = 1 :=
    valued_coe_isUnit (W₀.isUnit_vEval ht)
  have hw : ((W₀.wEval t : v.adicCompletionIntegers K) : v.adicCompletion K) =
      (t : v.adicCompletion K) ^ 3 * ((W₀.vEval t : v.adicCompletionIntegers K) :
        v.adicCompletion K) := by
    rw [W₀.wEval_eq_cube_mul ht]
    push_cast
    rfl
  have ht0' : Valued.v (t : v.adicCompletion K) ≠ 0 := by
    simp only [ne_eq, _root_.map_eq_zero, ZeroMemClass.coe_eq_zero]
    exact ht0
  rw [map_div₀, hw, map_mul, map_pow, hvE, mul_one, inv_pow, pow_succ',
    div_mul_eq_div_div, div_self ht0', one_div]

/-- The parameter of a sum of `𝔪`-points lies in every `𝔪`-power containing both
parameters (evaluation of the addition series preserves the level). -/
private lemma add_param_mem_pow {z z' : W₀.formalGroupLaw.Points} {n : ℕ}
    (hz : (z () : v.adicCompletionIntegers K) ∈
      maximalIdeal (v.adicCompletionIntegers K) ^ (n + 1))
    (hz' : (z' () : v.adicCompletionIntegers K) ∈
      maximalIdeal (v.adicCompletionIntegers K) ^ (n + 1)) :
    ((z + z') () : v.adicCompletionIntegers K) ∈
      maximalIdeal (v.adicCompletionIntegers K) ^ (n + 1) := by
  rw [W₀.add_apply_coe_eq_addEval]
  refine MvPSeries.eval_mem_maximalIdeal_pow (hasEval_pairElim (z ()).prop (z' ()).prop)
    (by rintro (j | j) <;> assumption) W₀.addSeries ?_
  rw [W₀.constantCoeff_addSeries]
  exact zero_mem _

/-- For a nonzero parameter `t ∈ 𝔪`, membership in `𝔪^(n+1)` is the pole condition on
the `x`-coordinate of the associated point. -/
private lemma exists_pi_pow_factor {π t : v.adicCompletionIntegers K} {n : ℕ}
    (hmax : maximalIdeal (v.adicCompletionIntegers K) = Ideal.span {π})
    (ht : t ∈ maximalIdeal (v.adicCompletionIntegers K) ^ (n + 1)) :
    ∃ s ∈ maximalIdeal (v.adicCompletionIntegers K), t = π ^ n * s := by
  rw [hmax, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ht
  obtain ⟨u, hu⟩ := ht
  refine ⟨π * u, ?_, by rw [hu, pow_succ]; ring⟩
  rw [hmax]
  exact Ideal.mem_span_singleton.mpr (dvd_mul_right ..)

private lemma points_ne_zero_param {z : W₀.formalGroupLaw.Points} (hz0 : z ≠ 0) :
    (z () : v.adicCompletionIntegers K) ≠ 0 :=
  fun h ↦ hz0 (funext fun i ↦ by cases i; exact Subtype.ext h)

/-- A point of the formal group killed by a prime different from the residue
characteristic is trivial. -/
private lemma points_eq_zero_of_nsmul_prime_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpmem : (p : v.adicCompletionIntegers K) ∈ maximalIdeal (v.adicCompletionIntegers K))
    (hqp : q ≠ p) {z : W₀.formalGroupLaw.Points} (hz : q • z = 0) : z = 0 := by
  by_contra hz0
  obtain ⟨k, hk1, hkv⟩ := ChabautyColeman.exists_valued_eq_exp_neg (z ()).prop
    (points_ne_zero_param hz0)
  have htk : (z () : v.adicCompletionIntegers K) ∈
      maximalIdeal (v.adicCompletionIntegers K) ^ k :=
    (v.mem_maximalIdeal_pow_iff (K := K)).mpr hkv.le
  have hcong := (W₀.nsmul_apply_coe_mem_and_sub_mem (Nat.one_le_iff_ne_zero.mp hk1) htk q).2
  rw [hz, FormalGroupLaw.zero_apply_coe, zero_sub, nsmul_eq_mul] at hcong
  obtain ⟨u, hu⟩ := (isUnit_natCast_of_not_dvd hp hpmem
    fun hdvd ↦ hqp ((Nat.prime_dvd_prime_iff_eq hp hq).mp hdvd).symm).exists_left_inv
  have ht2k : (z () : v.adicCompletionIntegers K) ∈
      maximalIdeal (v.adicCompletionIntegers K) ^ (2 * k) := by
    rw [show (z () : v.adicCompletionIntegers K) = u * ((q : v.adicCompletionIntegers K) *
      (z () : v.adicCompletionIntegers K)) by rw [← mul_assoc, hu, one_mul]]
    exact Ideal.mul_mem_left _ _ (by simpa using neg_mem hcong)
  have hle := (v.mem_maximalIdeal_pow_iff (K := K)).mp ht2k
  rw [hkv, exp_le_exp] at hle
  push_cast at hle
  lia

/-- A one-variable power series without constant term splits as `c·X + A + B`, where `c` is its
linear coefficient, `A` keeps the coefficients in degrees `≠ 1` prime to `p`, and `B` has no
coefficients in degrees `< p`. -/
private lemma exists_eq_C_mul_X_add_add {O : Type*} [CommRing O] {f : MvPowerSeries Unit O}
    (hf : constantCoeff f = 0) (p : ℕ) :
    ∃ A B : MvPowerSeries Unit O, f = C (coeff (Finsupp.single () 1) f) * X () + (A + B) ∧
      (∀ d, coeff d A = if ¬ p ∣ d () ∧ d () ≠ 1 then coeff d f else 0) ∧
      (∀ d : Unit →₀ ℕ, d.degree < 2 → coeff d A = 0) ∧
      (∀ d : Unit →₀ ℕ, d.degree < p → coeff d B = 0) := by
  obtain ⟨A, hA⟩ : ∃ A : MvPowerSeries Unit O, ∀ d,
      coeff d A = if ¬ p ∣ d () ∧ d () ≠ 1 then coeff d f else 0 :=
    ⟨fun d ↦ if ¬ p ∣ d () ∧ d () ≠ 1 then coeff d f else 0, fun _ ↦ rfl⟩
  refine ⟨A, f - C (coeff (Finsupp.single () 1) f) * X () - A, by ring, hA, fun d hd ↦ ?_,
    fun d hd ↦ ?_⟩
  all_goals obtain ⟨n, rfl⟩ : ∃ n, d = Finsupp.single () n := ⟨_, Finsupp.unique_single d⟩
  all_goals rw [Finsupp.degree_single] at hd
  · rw [hA, Finsupp.single_eq_same]
    obtain rfl | rfl : n = 0 ∨ n = 1 := by lia
    all_goals simp
  rw [map_sub, map_sub, coeff_C_mul, coeff_X, hA, Finsupp.single_eq_same]
  obtain rfl | hn1 := eq_or_ne n 1
  · simp
  rw [ite_eq_right ((Finsupp.single_injective ()).ne hn1)]
  obtain rfl | hn0 := eq_or_ne n 0
  · simpa [coeff_zero_eq_constantCoeff_apply] using hf
  rw [ite_eq_left ⟨Nat.not_dvd_of_pos_of_lt (by lia) hd, hn1⟩]
  ring

/-- The multiplication-by-`p` series splits as `p·X + A + B` with `A` supported in
degrees `≥ 2` prime to `p` with coefficients divisible by `p`, and `B` supported in
degrees divisible by `p`. -/
private lemma exists_mulSeries_split [CharZero K] {p : ℕ} (hp : p.Prime)
    (hpmem : (p : v.adicCompletionIntegers K) ∈ maximalIdeal (v.adicCompletionIntegers K)) :
    ∃ A B : MvPowerSeries Unit (v.adicCompletionIntegers K),
      W₀.formalGroupLaw.mulSeries p = MvPowerSeries.C (p : v.adicCompletionIntegers K) *
          MvPowerSeries.X () + (A + B) ∧
      (∀ d : Unit →₀ ℕ, MvPowerSeries.coeff d A ∈
        Ideal.span {(p : v.adicCompletionIntegers K)}) ∧
      (∀ d : Unit →₀ ℕ, d.degree < 2 → MvPowerSeries.coeff d A = 0) ∧
      (∀ d : Unit →₀ ℕ, d.degree < p → MvPowerSeries.coeff d B = 0) := by
  obtain ⟨A, B, hf, hA, hA2, hBp⟩ :=
    exists_eq_C_mul_X_add_add (W₀.formalGroupLaw.constantCoeff_mulSeries p) p
  rw [coeff_single_mulSeries] at hf
  refine ⟨A, B, hf, fun d ↦ ?_, hA2, hBp⟩
  rw [hA]
  split_ifs with h
  · exact coeff_mulSeries_mem_span W₀.formalGroupLaw hp hpmem h.1
  · exact zero_mem _

/-- The absolute ramification index of the residue characteristic: `v(p) = exp(-e)` with
`1 ≤ e`, and `e ≤ p - 2` under the ramification condition `p ∉ 𝔪^(p-1)`. -/
private lemma exists_ramificationBound [CharZero K] {p : ℕ} (hp : p.Prime)
    (hpmem : (p : v.adicCompletionIntegers K) ∈ maximalIdeal (v.adicCompletionIntegers K))
    (hpram : (p : v.adicCompletionIntegers K) ∉
      maximalIdeal (v.adicCompletionIntegers K) ^ (p - 1)) :
    ∃ e : ℕ, 1 ≤ e ∧ e ≤ p - 2 ∧
      Valued.v (((p : v.adicCompletionIntegers K) : v.adicCompletionIntegers K) :
        v.adicCompletion K) = exp (-(e : ℤ)) ∧
      (p : v.adicCompletionIntegers K) ∈ maximalIdeal (v.adicCompletionIntegers K) ^ e := by
  have hp0 : (p : v.adicCompletionIntegers K) ≠ 0 := fun h ↦ hp.ne_zero (by
    have hchar : CharZero (v.adicCompletion K) :=
      charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
    have h' := congrArg (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) h
    rw [map_natCast, map_zero] at h'
    exact_mod_cast h')
  obtain ⟨e, he1, hev⟩ := ChabautyColeman.exists_valued_eq_exp_neg hpmem hp0
  refine ⟨e, he1, ?_, hev, (v.mem_maximalIdeal_pow_iff (K := K)).mpr hev.le⟩
  by_contra hlt
  exact hpram ((v.mem_maximalIdeal_pow_iff (K := K)).mpr (by
    rw [hev, exp_le_exp]
    have := hp.two_le
    lia))

/-- If `p • z = 0` for a prime `p` in the maximal ideal, with `p ∈ 𝔪^e` for some `e ≤ p - 2`
and `z ∈ 𝔪^k` for some `k ≥ 1`, then `p·z ∈ 𝔪^(e+k+1)`: in `ψ_p(z) = p·z + A(z) + B(z) = 0`,
both tails lie in `𝔪^(e+k+1)`. -/
private lemma natCast_mul_mem_maximalIdeal_pow_of_nsmul_eq_zero [CharZero K] {p e k : ℕ}
    (hp : p.Prime)
    (hpmem : (p : v.adicCompletionIntegers K) ∈ maximalIdeal (v.adicCompletionIntegers K))
    (hpe : (p : v.adicCompletionIntegers K) ∈ maximalIdeal (v.adicCompletionIntegers K) ^ e)
    (hep : e ≤ p - 2) (hk : 1 ≤ k) {z : W₀.formalGroupLaw.Points}
    (htk : (z () : v.adicCompletionIntegers K) ∈ maximalIdeal (v.adicCompletionIntegers K) ^ k)
    (hz : p • z = 0) :
    (p : v.adicCompletionIntegers K) * z () ∈
      maximalIdeal (v.adicCompletionIntegers K) ^ (e + k + 1) := by
  obtain ⟨A, B, hsplit, hAmem, hAlow, hBlow⟩ := exists_mulSeries_split (W₀ := W₀) hp hpmem
  have hE := MvPSeries.hasEval_of_mem fun _ : Unit ↦ (z ()).prop
  have h0 := W₀.nsmul_apply_coe_eq_eval z p
  rw [hz, FormalGroupLaw.zero_apply_coe, hsplit, MvPSeries.eval_add hE, MvPSeries.eval_add hE,
    MvPSeries.eval_mul hE, MvPSeries.eval_C, MvPSeries.eval_X] at h0
  rw [eq_neg_of_add_eq_zero_left h0.symm]
  refine neg_mem (add_mem (Ideal.pow_le_pow_right (by lia)
    (MvPSeries.eval_mem_maximalIdeal_pow_add_mul hE (c := 2) (fun _ ↦ htk) A
      (fun d ↦ (Ideal.span_singleton_le_iff_mem _).mpr hpe (hAmem d)) hAlow))
    (Ideal.pow_le_pow_right ?_ (MvPSeries.eval_mem_maximalIdeal_pow_mul hE (fun _ ↦ htk) B hBlow)))
  lia [hp.two_le, Nat.sub_one_mul p k, Nat.le_mul_of_pos_right (p - 1) hk]

/-- A point of the formal group killed by the residue characteristic `p` is trivial
under the ramification condition `p ∉ 𝔪^(p-1)` (that is, `e < p − 1`): the value
`ψ_p(t) = p·t + A(t) + B(t)` cannot vanish, since `v(p·t)` beats both tails. -/
private lemma points_eq_zero_of_nsmul_residueChar [CharZero K] {p : ℕ} (hp : p.Prime)
    (hpmem : (p : v.adicCompletionIntegers K) ∈ maximalIdeal (v.adicCompletionIntegers K))
    (hpram : (p : v.adicCompletionIntegers K) ∉
      maximalIdeal (v.adicCompletionIntegers K) ^ (p - 1))
    {z : W₀.formalGroupLaw.Points} (hz : p • z = 0) : z = 0 := by
  by_contra hz0
  obtain ⟨k, hk, hkv⟩ := exists_valued_eq_exp_neg (z ()).prop (points_ne_zero_param hz0)
  obtain ⟨e, -, hep, hev, hpe⟩ := exists_ramificationBound hp hpmem hpram
  have hle := (v.mem_maximalIdeal_pow_iff (K := K)).mp
    (natCast_mul_mem_maximalIdeal_pow_of_nsmul_eq_zero hp hpmem hpe hep hk
      ((v.mem_maximalIdeal_pow_iff (K := K)).mpr hkv.le) hz)
  -- contradiction with the exact valuation `v(p·t) = exp (-(e+k))`
  rw [MulMemClass.coe_mul, map_mul, hev, hkv, ← exp_add, exp_le_exp] at hle
  push_cast at hle
  lia

/-- Division by a uniformizer: the maximal ideal of `𝒪_v` is additively isomorphic to
`𝒪_v` itself. -/
private lemma maximalIdeal_addEquiv {π : v.adicCompletionIntegers K} (hπ0 : π ≠ 0)
    (hmax : maximalIdeal (v.adicCompletionIntegers K) = Ideal.span {π}) :
    Nonempty (maximalIdeal (v.adicCompletionIntegers K) ≃+ v.adicCompletionIntegers K) :=
  ⟨((LinearEquiv.ofEq _ _ (by rw [hmax])).trans
    (LinearEquiv.toSpanNonzeroSingleton _ _ π hπ0).symm).toAddEquiv⟩

private lemma param_pow_iff {t : v.adicCompletionIntegers K}
    (hm : t ∈ maximalIdeal (v.adicCompletionIntegers K)) (h0 : t ≠ 0) (n : ℕ) :
    t ∈ maximalIdeal (v.adicCompletionIntegers K) ^ (n + 1) ↔
      exp (2 * (n + 1) : ℤ) ≤ Valued.v ((t : v.adicCompletion K) /
        ((W₀.wEval t : v.adicCompletionIntegers K) : v.adicCompletion K)) := by
  rw [valued_formalPoint_x hm h0, mem_maximalIdeal_pow_iff]
  have ht0' : Valued.v (t : v.adicCompletion K) ≠ 0 := by
    simp only [ne_eq, _root_.map_eq_zero, ZeroMemClass.coe_eq_zero]
    exact h0
  obtain ⟨m, hmv⟩ : ∃ m : ℤ, Valued.v (t : v.adicCompletion K) = exp m :=
    ⟨_, (exp_log ht0').symm⟩
  rw [hmv, ← exp_neg, ← exp_nsmul, exp_le_exp, exp_le_exp, nsmul_eq_mul]
  push_cast
  constructor <;> intro h <;> lia

/-- The parameter map modulo `𝔪^(k+2)` is additive on parameters in `𝔪^(k+1)`. -/
private lemma mk_add_param {k : ℕ} {z z' : W₀.formalGroupLaw.Points}
    (hz : (z () : v.adicCompletionIntegers K) ∈
      maximalIdeal (v.adicCompletionIntegers K) ^ (k + 1))
    (hz' : (z' () : v.adicCompletionIntegers K) ∈
      maximalIdeal (v.adicCompletionIntegers K) ^ (k + 1)) :
    Ideal.Quotient.mk (maximalIdeal (v.adicCompletionIntegers K) ^ (k + 2))
        (((z + z') ()) : v.adicCompletionIntegers K) =
      Ideal.Quotient.mk (maximalIdeal (v.adicCompletionIntegers K) ^ (k + 2)) (z ()) +
      Ideal.Quotient.mk (maximalIdeal (v.adicCompletionIntegers K) ^ (k + 2)) (z' ()) := by
  rw [← map_add (Ideal.Quotient.mk _)]
  refine (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr ?_
  rw [W₀.add_apply_coe_eq_addEval]
  refine le_iff_mem_imp_mem.mp
    (Ideal.pow_le_pow_right (m := k + 2) (n := 2 * (k + 1)) (by lia)) ?_
  exact W₀.addEval_sub_add_mem (Nat.succ_ne_zero k) hz hz'

private lemma finite_quotient_pow [Finite (R ⧸ v.asIdeal)] (m : ℕ) :
    Finite (v.adicCompletionIntegers K ⧸
      (maximalIdeal (v.adicCompletionIntegers K) ^ m)) := by
  have hfin : Finite (v.adicCompletionIntegers K ⧸
      maximalIdeal (v.adicCompletionIntegers K)) :=
    Finite.of_equiv _ (v.residueFieldEquivAdicCompletionIntegers (K := K)).toEquiv
  exact Ideal.finite_quotient_pow (IsNoetherian.noetherian _) m

/-- Closed balls (with nonzero radius) in the completion are open. -/
private lemma isOpen_le_ball (a : v.adicCompletion K) (m : ℤ) :
    IsOpen {b : v.adicCompletion K | Valued.v (b - a) ≤ exp m} := by
  obtain ⟨z, hz⟩ := v.valuedAdicCompletion_surjective K (exp m)
  have hr0 : Valued.v.restrict z ≠ 0 := fun h0 ↦ exp_ne_zero (hz ▸ (by
    rw [← Valuation.embedding_restrict, h0, map_zero] : Valued.v z = 0))
  have hset : {b : v.adicCompletion K | Valued.v (b - a) ≤ exp m} = (fun b ↦ b - a) ⁻¹'
      {y | Valued.v.restrict y ≤ Valued.v.restrict z} := by
    ext b
    rw [Set.mem_preimage, Set.mem_ofPred, Set.mem_ofPred,
      Valuation.restrict_le_iff_le_embedding, Valuation.embedding_restrict, hz]
  rw [hset]
  exact (Valued.isOpen_closedBall _ hr0).preimage (continuous_id.sub continuous_const)

open scoped Topology in
/-- A uniform group in which every neighbourhood of `1` contains a subgroup of finite index is
totally bounded: finitely many cosets of that subgroup cover it. -/
@[to_additive /-- A uniform additive group in which every neighbourhood of `0` contains a
subgroup of finite index is totally bounded: finitely many cosets of that subgroup cover it. -/]
theorem _root_.totallyBounded_univ_of_forall_mem_nhds_one {G : Type*} [Group G]
    [UniformSpace G] [IsUniformGroup G]
    (h : ∀ U ∈ 𝓝 (1 : G), ∃ H : Subgroup G, H.FiniteIndex ∧ (H : Set G) ⊆ U) :
    TotallyBounded (Set.univ : Set G) := by
  rw [totallyBounded_iff_subset_finite_iUnion_nhds_one]
  intro U hU
  obtain ⟨H, _, hHU⟩ := h U hU
  refine ⟨Set.range fun q : G ⧸ H ↦ q.out, Set.finite_range _, fun x _ ↦ ?_⟩
  obtain ⟨y, hy⟩ := QuotientGroup.mk_out_eq_mul H x
  refine Set.mem_iUnion₂.mpr ⟨_, Set.mem_range_self (x : G ⧸ H), ?_⟩
  rw [hy]
  exact Set.mem_smul_set.mpr ⟨y⁻¹, hHU (inv_mem y.prop), by simp⟩

/-- A ring with the `I`-adic topology is totally bounded when all quotients `A ⧸ I ^ n` are
finite. -/
theorem _root_.IsAdic.totallyBounded_univ {A : Type*} [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] {I : Ideal A} (hI : IsAdic I) (hfin : ∀ n, Finite (A ⧸ I ^ n)) :
    TotallyBounded (Set.univ : Set A) := by
  refine totallyBounded_univ_of_forall_mem_nhds_zero fun U hU ↦ ?_
  obtain ⟨n, -, hn⟩ := hI.hasBasis_nhds_zero.mem_iff.mp hU
  have : Finite (A ⧸ (I ^ n).toAddSubgroup) := hfin n
  exact ⟨(I ^ n).toAddSubgroup, AddSubgroup.finiteIndex_of_finite_quotient, hn⟩

/-- The valuation ring inside the completion is a compact subset: it is closed, and totally
bounded because the quotients `𝒪_v/𝔪^n` are finite. -/
private lemma isCompact_integerSet [Finite (R ⧸ v.asIdeal)] :
    IsCompact {a : v.adicCompletion K | Valued.v a ≤ 1} := by
  rw [isCompact_iff_totallyBounded_isComplete]
  refine ⟨?_, (Valued.isClosed_valuationSubring _).isComplete⟩
  have h := ((Fact.out : IsAdic (maximalIdeal (v.adicCompletionIntegers K))).totallyBounded_univ
    finite_quotient_pow).image uniformContinuous_subtypeVal
  rwa [Set.image_univ, Subtype.range_coe] at h

/-- The set of integral points of a Weierstrass curve over `K_v` is compact. -/
private lemma isCompact_integralPoints [Finite (R ⧸ v.asIdeal)] :
    IsCompact {p : (v.adicCompletion K) × (v.adicCompletion K) |
      W.Equation p.1 p.2 ∧ Valued.v p.1 ≤ 1 ∧ Valued.v p.2 ≤ 1} := by
  have hcl : IsClosed {p : (v.adicCompletion K) × (v.adicCompletion K) |
      W.Equation p.1 p.2} := by
    have hset : {p : (v.adicCompletion K) × (v.adicCompletion K) | W.Equation p.1 p.2} =
        {p : (v.adicCompletion K) × (v.adicCompletion K) |
          p.2 ^ 2 + W.a₁ * p.1 * p.2 + W.a₃ * p.2 =
            p.1 ^ 3 + W.a₂ * p.1 ^ 2 + W.a₄ * p.1 + W.a₆} := by
      ext p
      rw [Set.mem_ofPred, Set.mem_ofPred, W.equation_iff]
    rw [hset]
    exact isClosed_eq (by fun_prop) (by fun_prop)
  have hZeq : {p : (v.adicCompletion K) × (v.adicCompletion K) |
      W.Equation p.1 p.2 ∧ Valued.v p.1 ≤ 1 ∧ Valued.v p.2 ≤ 1} =
      ({a : v.adicCompletion K | Valued.v a ≤ 1} ×ˢ
        {a : v.adicCompletion K | Valued.v a ≤ 1}) ∩
      {p : (v.adicCompletion K) × (v.adicCompletion K) | W.Equation p.1 p.2} := by
    ext p
    simp only [Set.mem_ofPred, Set.mem_inter_iff, Set.mem_prod]
    tauto
  rw [hZeq]
  exact (isCompact_integerSet.prod isCompact_integerSet).inter_right hcl

end WeierstrassCurve.Affine

end

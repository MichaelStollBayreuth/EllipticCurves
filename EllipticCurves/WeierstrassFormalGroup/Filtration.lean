/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

public import EllipticCurves.WeierstrassFormalGroup.Foundations
public import EllipticCurves.IntegralModel
public import EllipticCurves.VariableChange
import all EllipticCurves.WeierstrassFormalGroup.Foundations

/-!
# The formal point, the filtration, and the structure of `E(K_v)`

Building on the valuation estimates, this file constructs the point `(t/w(t), -1/w(t))` of
`E(K_v)` attached to an `𝔪`-point of the formal group (`formalPoint`), proves the parametrization
is additive, and defines the filtration `E_{n+1}(K_v)` of points whose `x`-coordinate has a pole
of order at least `2(n+1)`.  It then proves torsion-freeness of the kernel of reduction `E₁(K_v)`
under the standard ramification condition, that every filtration step has finite index, and the
structure theorem: `E(K_v)` has a finite-index subgroup isomorphic to `(𝒪_v, +)`.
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

variable [W.IsElliptic]

include hW in
/-- The parametrized point of the kernel of reduction attached to a parameter `t ∈ 𝔪`,
`t ≠ 0`, is nonsingular. -/
theorem formalPoint_nonsingular
    (ht : t ∈ maximalIdeal (v.adicCompletionIntegers K)) (ht0 : t ≠ 0) :
    W.Nonsingular ((t : v.adicCompletion K) / (W₀.wEval t : v.adicCompletion K))
      (-1 / (W₀.wEval t : v.adicCompletion K)) := by
  exact W.chord_point_nonsingular (coe_wEval_eq hW ht) (coe_wEval_ne_zero ht ht0)
    W.isUnit_Δ.ne_zero

section

variable [DecidableEq (v.adicCompletion K)]

/-- The point of the kernel of reduction attached to an `𝔪`-point of the formal group of
the integral model `W₀`: the parameter `t` gives the affine point `(t/w(t), -1/w(t))`,
and `t = 0` gives the point at infinity. -/
noncomputable def formalPoint (z : W₀.formalGroupLaw.Points) : W.Point :=
  if h0 : (z () : v.adicCompletionIntegers K) = 0 then 0
  else .some _ _ (formalPoint_nonsingular hW (z ()).prop h0)

@[simp]
lemma formalPoint_of_param_eq_zero {z : W₀.formalGroupLaw.Points}
    (h0 : (z () : v.adicCompletionIntegers K) = 0) : formalPoint hW z = 0 :=
  dite_eq_left h0

lemma formalPoint_of_param_ne_zero {z : W₀.formalGroupLaw.Points}
    (h0 : (z () : v.adicCompletionIntegers K) ≠ 0) :
    formalPoint hW z = .some _ _ (formalPoint_nonsingular hW (z ()).prop h0) :=
  dite_eq_right h0

/-- The parametrization of the kernel of reduction is injective. -/
theorem formalPoint_injective : Function.Injective (formalPoint hW) := by
  intro z z' h
  suffices (z () : v.adicCompletionIntegers K) = z' () from funext fun _ ↦ Subtype.ext this
  by_cases h0 : (z () : v.adicCompletionIntegers K) = 0 <;>
    by_cases h0' : (z' () : v.adicCompletionIntegers K) = 0
  · rw [h0, h0']
  · simp [formalPoint_of_param_ne_zero hW h0', h0] at h
  · simp [formalPoint_of_param_ne_zero hW h0, h0'] at h
  · rw [formalPoint_of_param_ne_zero hW h0, formalPoint_of_param_ne_zero hW h0',
      Point.some.injEq] at h
    have hw : W₀.wEval (z ()) = W₀.wEval (z' ()) := by simpa [neg_div] using h.2
    rw [hw, div_left_inj₀ (coe_wEval_ne_zero (z' ()).prop h0')] at h
    exact_mod_cast h.1

/-- The Weierstrass fixed-point polynomial commutes with base change. -/
theorem _root_.WeierstrassCurve.map_wPoly {A B : Type*} [CommRing A] [CommRing B]
    (W : WeierstrassCurve A) (φ : A →+* B) (t r : A) :
    (W.map φ).wPoly (φ t) (φ r) = φ (W.wPoly t r) := by
  simp [WeierstrassCurve.wPoly]

/-- An affine point `(x, y)` with `y ≠ 0` gives the solution `(-x/y, -1/y)` of the Weierstrass
fixed-point equation in the `(t, w)`-chart. -/
theorem wPoly_neg_div_of_equation {F : Type*} [Field F] {W : Affine F} {x y : F}
    (h : W.Equation x y) (hy : y ≠ 0) : W.wPoly (-x / y) (-1 / y) = -1 / y := by
  rw [WeierstrassCurve.wPoly]
  linear_combination (norm := field) (W.equation_iff x y).mp h / y ^ 3

/-- The value `w(t)` is the unique solution in `𝔪` of the Weierstrass fixed-point equation
at a parameter `t ∈ 𝔪`. -/
theorem _root_.WeierstrassCurve.wEval_eq_of_wPoly_eq {O : Type*} [CommRing O] [IsLocalRing O]
    [UniformSpace O] [Fact (IsAdic (maximalIdeal O))] [IsUniformAddGroup O] [CompleteSpace O]
    [T2Space O] [IsTopologicalRing O] (W : WeierstrassCurve O) {t r : O}
    (ht : t ∈ maximalIdeal O) (hr : r ∈ maximalIdeal O) (h : W.wPoly t r = r) :
    W.wEval t = r :=
  W.eq_of_wPoly_fixed ht (W.wEval_mem ht) hr (W.wEval_eq ht) h.symm

/-- Every affine point with a pole of order at least `2` at `x` comes from a parameter
in `𝔪`. -/
theorem exists_formalPoint_eq_some {x y : v.adicCompletion K} (h : W.Nonsingular x y)
    (hx : exp (2 : ℤ) ≤ Valued.v x) :
    ∃ z : W₀.formalGroupLaw.Points, formalPoint hW z = .some x y h := by
  obtain ⟨hy0, hs, hr⟩ := valued_of_mem hW h.left hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  set t : v.adicCompletionIntegers K := ⟨-x / y, hs.trans (by simp)⟩
  set r : v.adicCompletionIntegers K := ⟨-1 / y, hr.trans (by simp)⟩
  have htm : t ∈ maximalIdeal (v.adicCompletionIntegers K) := mem_maximalIdeal_iff.mpr hs
  have ht0 : t ≠ 0 := Subtype.coe_ne_coe.mp (by simpa [t] using ⟨hx0, hy0⟩)
  have hw : W₀.wEval t = r := by
    refine W₀.wEval_eq_of_wPoly_eq htm (mem_maximalIdeal_iff.mpr hr) (Subtype.ext ?_)
    rw [← algebraMap_eq_coe, ← map_wPoly, hW]
    exact wPoly_neg_div_of_equation h.left hy0
  refine ⟨fun _ ↦ ⟨t, htm⟩, (formalPoint_of_param_ne_zero hW ht0).trans ?_⟩
  simp only [Point.some.injEq, hw, t, r]
  constructor <;> field

theorem formalPoint_eq_zero_iff {z : W₀.formalGroupLaw.Points} :
    formalPoint hW z = 0 ↔ (z () : v.adicCompletionIntegers K) = 0 := by
  refine ⟨fun h ↦ ?_, formalPoint_of_param_eq_zero hW⟩
  by_contra h0
  rw [formalPoint_of_param_ne_zero hW h0] at h
  exact absurd h (by simp)

include hW in
/-- The parametrization intertwines the formal inverse with negation of points. -/
theorem formalPoint_negPoint (z : W₀.formalGroupLaw.Points) :
    formalPoint hW (W₀.negPoint z) = -formalPoint hW z := by
  rcases eq_or_ne ((z ()) : v.adicCompletionIntegers K) 0 with h0 | h0
  · rw [formalPoint_of_param_eq_zero hW h0, formalPoint_of_param_eq_zero hW
      (by rw [W₀.negPoint_apply_coe, h0, W₀.iotaEval_zero]), neg_zero]
  · have hm := (z ()).prop
    have hι0 : W₀.iotaEval (z () : v.adicCompletionIntegers K) ≠ 0 :=
      W₀.iotaEval_ne_zero hm h0
    rw [formalPoint_of_param_ne_zero hW h0,
      formalPoint_of_param_ne_zero hW (by rw [W₀.negPoint_apply_coe]; exact hι0),
      Point.neg_some]
    simp only [Point.some.injEq, W₀.negPoint_apply_coe]
    have hWT0 := coe_wEval_ne_zero (W₀ := W₀) hm h0
    have hDU0 := coe_duEval_ne_zero (W₀ := W₀) hm
    constructor
    · rw [coe_iotaEval_eq hm, coe_wEval_iotaEval hm]
      field_simp
    · rw [coe_wEval_iotaEval hm, Affine.negY]
      field_simp
      linear_combination -coe_uEval_mul_duEval hm +
        ((W₀.duEval (z ()) : v.adicCompletionIntegers K) : v.adicCompletion K) *
          coe_uEval_eq hW hm

-- lint: allow omit: helper inside a section with a `DecidableEq` variable
omit [DecidableEq (v.adicCompletion K)] in
private lemma coe_iotaEval_div_wEval_iotaEval
    (hm : t ∈ maximalIdeal (v.adicCompletionIntegers K)) :
    ((W₀.iotaEval t : v.adicCompletionIntegers K) : v.adicCompletion K) /
        ((W₀.wEval (W₀.iotaEval t) : v.adicCompletionIntegers K) : v.adicCompletion K) =
      (t : v.adicCompletion K) / (W₀.wEval t : v.adicCompletion K) := by
  rw [coe_iotaEval_eq hm, coe_wEval_iotaEval hm, neg_div_neg_eq,
    mul_div_mul_right _ _ (coe_duEval_ne_zero hm)]

-- lint: allow omit: helper inside a section with `IsElliptic` and `DecidableEq` variables
omit [W.IsElliptic] [DecidableEq (v.adicCompletion K)] in
include hW in
private lemma neg_one_div_coe_wEval_iotaEval
    (hm : t ∈ maximalIdeal (v.adicCompletionIntegers K)) :
    -1 / ((W₀.wEval (W₀.iotaEval t) : v.adicCompletionIntegers K) : v.adicCompletion K) =
      (1 - W.a₁ * t - W.a₃ * (W₀.wEval t : v.adicCompletion K)) /
        (W₀.wEval t : v.adicCompletion K) := by
  rw [coe_wEval_iotaEval hm, ← coe_uEval_eq hW hm, neg_div_neg_eq, ← coe_uEval_mul_duEval hm,
    mul_div_mul_right _ _ (coe_duEval_ne_zero hm)]

include hW in
/-- The chord addition at the level of parameters: for `t₁, t₂ ∈ 𝔪` nonzero with distinct
`x`-coordinates and nonvanishing third root `T`, the sum of the parametrized points is the
point with parameter `ι̂(T)`. -/
private lemma paramPoint_add {t₁ t₂ : v.adicCompletionIntegers K}
    (hm : t₁ ∈ maximalIdeal (v.adicCompletionIntegers K))
    (hm' : t₂ ∈ maximalIdeal (v.adicCompletionIntegers K))
    (h0 : t₁ ≠ 0) (h0' : t₂ ≠ 0)
    (hx : ((t₁ : v.adicCompletion K)) *
        ((W₀.wEval t₂ : v.adicCompletionIntegers K) : v.adicCompletion K) ≠
      ((t₂ : v.adicCompletion K)) *
        ((W₀.wEval t₁ : v.adicCompletionIntegers K) : v.adicCompletion K))
    (hT0 : W₀.thirdRootEval t₁ t₂ ≠ 0)
    (hιm : W₀.iotaEval (W₀.thirdRootEval t₁ t₂) ∈ maximalIdeal (v.adicCompletionIntegers K))
    (hι0 : W₀.iotaEval (W₀.thirdRootEval t₁ t₂) ≠ 0) :
    (.some _ _ (formalPoint_nonsingular hW hm h0) : W.Point) +
        .some _ _ (formalPoint_nonsingular hW hm' h0') =
      .some _ _ (formalPoint_nonsingular hW hιm hι0) := by
  have hTm := W₀.thirdRootEval_mem hm hm'
  have hslope := congr(($(W₀.slopeEval_mul_sub hm hm') : v.adicCompletion K))
  have hNc := congr(($(W₀.interceptEval_eq hm hm') : v.adicCompletion K))
  have hT₃c := congr(($(W₀.thirdRootEval_relation hm hm') : v.adicCompletion K))
  have hwTc := congr(($(W₀.wEval_thirdRootEval hm hm') : v.adicCompletion K))
  push_cast at hslope hNc hT₃c hwTc
  rw [coe_a₁ hW, coe_a₂ hW, coe_a₃ hW, coe_a₄ hW, coe_a₆ hW] at hT₃c
  obtain ⟨h₃, hsum⟩ := W.chord_point_add (coe_wEval_eq hW hm) (coe_wEval_eq hW hm')
    hslope hNc hT₃c hwTc (coe_chordCoeff_ne_zero hW (W₀.slopeEval_mem hm hm'))
    (coe_wEval_ne_zero hm h0) (coe_wEval_ne_zero hm' h0') (coe_wEval_ne_zero hTm hT0)
    (sub_ne_zero.mpr hx) (formalPoint_nonsingular hW hm h0) (formalPoint_nonsingular hW hm' h0')
  rw [hsum, Point.some.injEq]
  exact ⟨(coe_iotaEval_div_wEval_iotaEval hTm).symm, (neg_one_div_coe_wEval_iotaEval hW hTm).symm⟩

include hW in
/-- The chord case of additivity: two nonzero parameters whose points have distinct
`x`-coordinates. -/
private lemma formalPoint_add_of_x_ne {z z' : W₀.formalGroupLaw.Points}
    (h0 : (z () : v.adicCompletionIntegers K) ≠ 0)
    (h0' : (z' () : v.adicCompletionIntegers K) ≠ 0)
    (hx : ((z () : v.adicCompletionIntegers K) : v.adicCompletion K) *
        ((W₀.wEval (z' ()) : v.adicCompletionIntegers K) : v.adicCompletion K) ≠
      ((z' () : v.adicCompletionIntegers K) : v.adicCompletion K) *
        ((W₀.wEval (z ()) : v.adicCompletionIntegers K) : v.adicCompletion K)) :
    formalPoint hW (z + z') = formalPoint hW z + formalPoint hW z' := by
  have hm := (z ()).prop
  have hm' := (z' ()).prop
  have hT0 := W₀.thirdRootEval_ne_zero hm hm' (mod_cast hx)
  have hTm := W₀.thirdRootEval_mem hm hm'
  have hι0 := W₀.iotaEval_ne_zero hTm hT0
  have hp := (W₀.add_apply_coe_eq_addEval z z').trans (W₀.addEval_eq hm hm')
  rw [formalPoint_of_param_ne_zero hW h0, formalPoint_of_param_ne_zero hW h0',
    formalPoint_of_param_ne_zero hW (hp ▸ hι0),
    paramPoint_add hW hm hm' h0 h0' hx hT0 (W₀.iotaEval_mem hTm) hι0]
  simp only [hp]

end

include hW in
/-- Two nonzero parameters whose points share their `x`-coordinate agree up to the formal
inverse. -/
private lemma eq_or_eq_negPoint_of_x_cond {z z' : W₀.formalGroupLaw.Points}
    (h0 : (z () : v.adicCompletionIntegers K) ≠ 0)
    (h0' : (z' () : v.adicCompletionIntegers K) ≠ 0)
    (hx : ((z () : v.adicCompletionIntegers K) : v.adicCompletion K) *
        ((W₀.wEval (z' ()) : v.adicCompletionIntegers K) : v.adicCompletion K) =
      ((z' () : v.adicCompletionIntegers K) : v.adicCompletion K) *
        ((W₀.wEval (z ()) : v.adicCompletionIntegers K) : v.adicCompletion K)) :
    z' = z ∨ z' = W₀.negPoint z := by
  classical
  have hw0 := coe_wEval_ne_zero (W₀ := W₀) (z ()).prop h0
  have hw0' := coe_wEval_ne_zero (W₀ := W₀) (z' ()).prop h0'
  have hxeq : ((z' () : v.adicCompletionIntegers K) : v.adicCompletion K) /
      ((W₀.wEval (z' ()) : v.adicCompletionIntegers K) : v.adicCompletion K) =
      ((z () : v.adicCompletionIntegers K) : v.adicCompletion K) /
        ((W₀.wEval (z ()) : v.adicCompletionIntegers K) : v.adicCompletion K) := by
    rw [div_eq_div_iff hw0' hw0]
    linear_combination -hx
  have h := (Point.X_eq_iff (h₁ := formalPoint_nonsingular hW (z' ()).prop h0')
    (h₂ := formalPoint_nonsingular hW (z ()).prop h0)).mp hxeq
  rw [← formalPoint_of_param_ne_zero hW h0', ← formalPoint_of_param_ne_zero hW h0,
    ← formalPoint_negPoint hW] at h
  exact h.imp (formalPoint_injective hW ·) (formalPoint_injective hW ·)

variable [DecidableEq (v.adicCompletion K)]

include hW in
/-- Additivity of the parametrization when the parameters are distinct and not related by
the formal inverse. -/
private lemma formalPoint_add_of_ne {z z' : W₀.formalGroupLaw.Points}
    (h0 : (z () : v.adicCompletionIntegers K) ≠ 0)
    (h0' : (z' () : v.adicCompletionIntegers K) ≠ 0)
    (hne : z' ≠ z) (hnneg : z' ≠ W₀.negPoint z) :
    formalPoint hW (z + z') = formalPoint hW z + formalPoint hW z' := by
  refine formalPoint_add_of_x_ne hW h0 h0' fun hx ↦ ?_
  rcases eq_or_eq_negPoint_of_x_cond hW h0 h0' hx with h | h
  · exact hne h
  · exact hnneg h

include hW in
/-- If additivity holds for a pair whose second point is not the negative of the first,
the parameter of the sum does not vanish. -/
private lemma add_param_ne_zero {z w : W₀.formalGroupLaw.Points}
    (hc : formalPoint hW (z + w) = formalPoint hW z + formalPoint hW w)
    (hne : w ≠ W₀.negPoint z) :
    ((z + w) () : v.adicCompletionIntegers K) ≠ 0 := by
  intro h
  rw [formalPoint_of_param_eq_zero hW h] at hc
  refine hne (formalPoint_injective hW ?_)
  rw [formalPoint_negPoint hW]
  exact eq_neg_of_add_eq_zero_right hc.symm

variable [CharZero K]

include hW in
/-- The doubling case of additivity, via an auxiliary point of very small valuation
(which turns all needed additions into chord cases). -/
private lemma formalPoint_add_self {z : W₀.formalGroupLaw.Points}
    (h0 : (z () : v.adicCompletionIntegers K) ≠ 0)
    (h2t : (z () : v.adicCompletionIntegers K) ≠ W₀.iotaEval (z ())) :
    formalPoint hW (z + z) = formalPoint hW z + formalPoint hW z := by
  obtain ⟨u, hu0, hune, hunneg, hnune, hnunneg, huιu⟩ := exists_aux_point h0
  have hnu0 : ((W₀.negPoint u) () : v.adicCompletionIntegers K) ≠ 0 :=
    W₀.iotaEval_ne_zero (u ()).prop hu0
  have hnuu : W₀.negPoint u ≠ u := ne_of_coe_ne huιu.symm
  have hnzz : W₀.negPoint z ≠ z := ne_of_coe_ne h2t.symm
  have c1 := formalPoint_add_of_ne hW h0 hu0 hune hunneg
  have c2 := formalPoint_add_of_ne hW h0 hnu0 hnune hnunneg
  have c3 := formalPoint_add_of_ne hW (add_param_ne_zero hW c1 hunneg)
    (add_param_ne_zero hW c2 hnunneg) (fun h ↦ hnuu ?_) fun h ↦ hnzz ?_
  · rw [add_add_add_comm, W₀.add_negPoint, add_zero, c1, c2, formalPoint_negPoint hW] at c3
    rw [c3]
    abel
  · refine formalPoint_injective hW (add_left_cancel (a := formalPoint hW z) ?_)
    rw [← c1, ← c2, h]
  · refine formalPoint_injective hW ?_
    simpa [c1, c2, formalPoint_negPoint hW, add_comm] using (congrArg (formalPoint hW) h).symm

include hW in
/-- The parametrization of the kernel of reduction is additive. -/
theorem formalPoint_add (z z' : W₀.formalGroupLaw.Points) :
    formalPoint hW (z + z') = formalPoint hW z + formalPoint hW z' := by
  rcases eq_or_ne (z () : v.adicCompletionIntegers K) 0 with h0 | h0
  · have hz : z = 0 := funext fun _ ↦ Subtype.ext h0
    rw [hz, zero_add, formalPoint_of_param_eq_zero hW (z := 0) (by simp), zero_add]
  rcases eq_or_ne (z' () : v.adicCompletionIntegers K) 0 with h0' | h0'
  · have hz' : z' = 0 := funext fun _ ↦ Subtype.ext h0'
    rw [hz', add_zero, formalPoint_of_param_eq_zero hW (z := 0) (by simp), add_zero]
  rcases eq_or_ne (z' () : v.adicCompletionIntegers K) (W₀.iotaEval (z ())) with hinv | hinv
  · have hz' : z' = W₀.negPoint z := funext fun _ ↦ Subtype.ext hinv
    rw [hz', W₀.add_negPoint, formalPoint_of_param_eq_zero hW (z := 0) (by simp),
      formalPoint_negPoint hW, add_neg_cancel]
  rcases eq_or_ne (z' () : v.adicCompletionIntegers K) (z () : v.adicCompletionIntegers K)
    with heqp | hnep
  · have hz' : z' = z := funext fun _ ↦ Subtype.ext heqp
    rw [hz']
    exact formalPoint_add_self hW h0 fun h ↦ hinv (heqp.trans h)
  · exact formalPoint_add_of_ne hW h0 h0'
      (fun h ↦ hnep (congrArg (fun w ↦ (w () : v.adicCompletionIntegers K)) h))
      (fun h ↦ hinv (congrArg (fun w ↦ (w () : v.adicCompletionIntegers K)) h))

-- lint: allow omit: helper inside a section that includes [CharZero K]
omit [CharZero K] in
/-- On a point `(x, y)` of the kernel of reduction with parameter `z`, the bound
`exp (2 * (n + 1)) ≤ v(x)` on the pole of `x` says exactly that `z` lies in `𝔪^(n+1)`. -/
theorem exp_le_valued_iff_mem_pow_of_formalPoint_eq_some {z : W₀.formalGroupLaw.Points}
    {x y : v.adicCompletion K} {h : W.Nonsingular x y} (hz : formalPoint hW z = .some x y h)
    (n : ℕ) : exp (2 * (n + 1) : ℤ) ≤ Valued.v x ↔
      (z () : v.adicCompletionIntegers K) ∈
        maximalIdeal (v.adicCompletionIntegers K) ^ (n + 1) := by
  have h0 : (z () : v.adicCompletionIntegers K) ≠ 0 := fun h0 ↦
    Point.some_ne_zero h (hz.symm.trans (formalPoint_of_param_eq_zero hW h0))
  rw [formalPoint_of_param_ne_zero hW h0, Point.some.injEq] at hz
  rw [← hz.1, param_pow_iff (z ()).prop h0 n]

/-- For an elliptic curve `W` over `K_v` with an integral model `W₀` and `n : ℕ`, the
subgroup `E_{n+1}(K_v)` of points `(x, y)` with `exp (2 * (n + 1)) ≤ v(x)` (a pole of order
at least `2(n + 1)` at `x`, together with `0`); this is the kernel of reduction modulo
`𝔪^(n+1)`, isomorphic to the group `Ê(𝔪^(n+1))` of points of the formal group of `W₀`
(Silverman, VII.2.2).  Closure under addition comes from the formal group: both summands
are parametrized by `𝔪^(n+1)`-parameters, and the addition series preserves that level. -/
def filtration (hW : W₀.map (algebraMap (v.adicCompletionIntegers K)
    (v.adicCompletion K)) = W) (n : ℕ) : AddSubgroup W.Point where
  carrier := {P | match P with
    | .zero => True
    | .some x _ _ => exp (2 * (n + 1) : ℤ) ≤ Valued.v x}
  zero_mem' := trivial
  neg_mem' {P} hP := by cases P <;> exact hP
  add_mem' {P Q} hP hQ := by
    match P, Q with
    | .zero, Q => rwa [← Point.zero_def, zero_add]
    | .some x₁ y₁ h₁, .zero => rwa [← Point.zero_def, add_zero]
    | .some x₁ y₁ h₁, .some x₂ y₂ h₂ =>
      obtain ⟨z, hz⟩ := exists_formalPoint_eq_some hW h₁ ((exp_le_exp.mpr (by lia)).trans hP)
      obtain ⟨z', hz'⟩ := exists_formalPoint_eq_some hW h₂ ((exp_le_exp.mpr (by lia)).trans hQ)
      have hm := add_param_mem_pow
        ((exp_le_valued_iff_mem_pow_of_formalPoint_eq_some hW hz n).mp hP)
        ((exp_le_valued_iff_mem_pow_of_formalPoint_eq_some hW hz' n).mp hQ)
      rw [← hz, ← hz', ← formalPoint_add hW]
      rcases he : formalPoint hW (z + z') with _ | ⟨x, y, h⟩
      · trivial
      · exact (exp_le_valued_iff_mem_pow_of_formalPoint_eq_some hW he n).mpr hm

variable {hW : W₀.map (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) = W}
  {n : ℕ}

@[simp]
lemma some_mem_filtration {x y : v.adicCompletion K} {h : W.Nonsingular x y} :
    (.some x y h : W.Point) ∈ filtration hW n ↔ exp (2 * (n + 1) : ℤ) ≤ Valued.v x := Iff.rfl

/-- The filtration correspondence: the parameter lies in `𝔪^(n+1)` exactly when the
associated point lies in the filtration step `E_{n+1}(K_v)`. -/
theorem mem_pow_iff_formalPoint_mem_filtration (z : W₀.formalGroupLaw.Points) (n : ℕ) :
    (z () : v.adicCompletionIntegers K) ∈
        maximalIdeal (v.adicCompletionIntegers K) ^ (n + 1) ↔
      formalPoint hW z ∈ filtration hW n := by
  rcases eq_or_ne (z () : v.adicCompletionIntegers K) 0 with h0 | h0
  · simp [h0]
  · rw [formalPoint_of_param_ne_zero hW h0, some_mem_filtration]
    exact param_pow_iff (z ()).prop h0 n

/-- Every point of the kernel of reduction comes from a parameter in `𝔪`: the
parametrization by the `𝔪`-points of the formal group is surjective onto
`filtration hW 0`. -/
theorem formalPoint_surjective {P : W.Point} (hP : P ∈ filtration hW 0) :
    ∃ z : W₀.formalGroupLaw.Points, formalPoint hW z = P := by
  match P with
  | .zero => exact ⟨0, formalPoint_of_param_eq_zero hW (z := 0) (by simp)⟩
  | .some x y h =>
    rw [some_mem_filtration] at hP
    exact exists_formalPoint_eq_some hW h (le_trans (exp_le_exp.mpr (by lia)) hP)

/-- The `𝔪`-points of the formal group law of an integral model `W₀` of `W` are the kernel
of reduction `E₁(K_v) = filtration hW 0`, via `z ↦ (x, y)` with `x = z/w(z)`,
`y = -1/w(z)`; the equivalence matches the filtration by valuation on both sides
(Silverman, VII.2.2). -/
theorem exists_points_equiv_filtration :
    ∃ θ : W₀.formalGroupLaw.Points ≃+ filtration hW 0,
      ∀ (z : W₀.formalGroupLaw.Points) (n : ℕ),
        ((z () : v.adicCompletionIntegers K) ∈
            maximalIdeal (v.adicCompletionIntegers K) ^ (n + 1) ↔
          ((θ z : filtration hW 0) : W.Point) ∈ filtration hW n) := by
  have hmap : ∀ z : W₀.formalGroupLaw.Points, formalPoint hW z ∈ filtration hW 0 :=
    fun z ↦ (mem_pow_iff_formalPoint_mem_filtration z 0).mp (by
      rw [pow_one]
      exact (z ()).prop)
  let f : W₀.formalGroupLaw.Points →+ filtration hW 0 :=
    { toFun := fun z ↦ ⟨formalPoint hW z, hmap z⟩
      map_zero' := Subtype.ext (formalPoint_of_param_eq_zero hW (z := 0) (by simp))
      map_add' := fun z z' ↦ Subtype.ext (formalPoint_add hW z z') }
  refine ⟨AddEquiv.ofBijective f
    ⟨fun z z' h ↦ formalPoint_injective hW (congrArg Subtype.val h), fun P ↦ ?_⟩,
    fun z n ↦ ?_⟩
  · obtain ⟨z, hz⟩ := formalPoint_surjective P.prop
    exact ⟨z, Subtype.ext hz⟩
  · exact mem_pow_iff_formalPoint_mem_filtration z n

/-- The filtration is decreasing. -/
theorem filtration_anti {m n : ℕ} (hmn : m ≤ n) : filtration hW n ≤ filtration hW m := by
  intro P hP
  match P with
  | .zero => trivial
  | .some x y h =>
    rw [some_mem_filtration] at hP ⊢
    refine le_trans (exp_le_exp.mpr ?_) hP
    lia

theorem _root_.Valuation.map_sq_add_mul_add_of_one_lt {R Γ₀ : Type*} [Ring R]
    [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation R Γ₀) {L a b : R} (hL : 1 < v L)
    (ha : v a ≤ 1) (hb : v b ≤ 1) :
    v (L ^ 2 + a * L + b) = v L ^ 2 := by
  have haL : v (a * L) < v (L ^ 2) := by
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left' ha).trans_lt (lt_self_pow₀ hL one_lt_two)
  have h2 : v (L ^ 2 + a * L) = v L ^ 2 := by rw [v.map_add_eq_of_lt_left haL, map_pow]
  rw [v.map_add_eq_of_lt_left (h2 ▸ hb.trans_lt (one_lt_pow₀ hL two_ne_zero)), h2]

/-- If the chord slope towards the negative of the base point has valuation at least
`exp 1`, the difference of the two (integral) points lies in the kernel of reduction. -/
private lemma sub_mem_filtration_of_slope {x₀ y₀ x y : v.adicCompletion K}
    (h₀ : W.Nonsingular x₀ y₀) (h : W.Nonsingular x y) (hxx : x ≠ x₀)
    (hx₀ : Valued.v x₀ ≤ 1) (hxI : Valued.v x ≤ 1)
    (hs : exp (1 : ℤ) ≤ Valued.v ((y - W.negY x₀ y₀) / (x - x₀))) :
    (.some x y h : W.Point) - .some x₀ y₀ h₀ ∈ filtration hW 0 := by
  have hb : Valued.v (-(W.a₂ + (x + x₀))) ≤ 1 := by
    rw [Valuation.map_neg]
    exact Valuation.map_add_le _ (valued_a₂ hW) (Valuation.map_add_le _ hxI hx₀)
  rw [sub_eq_add_neg, Point.neg_some, Point.add_some (fun hc ↦ hxx hc.1), some_mem_filtration,
    slope_of_X_ne hxx, addX, sub_sub, sub_sub, sub_eq_add_neg,
    Valuation.map_sq_add_mul_add_of_one_lt _ ((one_lt_exp_iff.mpr one_pos).trans_le hs)
      (valued_a₁ hW) hb]
  simpa [← exp_nsmul] using pow_le_pow_left' hs 2

/-- At a nonsingular point with `y = negY x y` (a `2`-torsion point), the partial derivative of
the Weierstrass polynomial in `X` does not vanish. -/
lemma Nonsingular.evalEval_polynomialX_ne_zero_of_eq_negY {A : Type*} [CommRing A]
    {W' : Affine A} {x y : A} (h : W'.Nonsingular x y) (hy : y = W'.negY x y) :
    W'.polynomialX.evalEval x y ≠ 0 :=
  h.2.resolve_right fun hc ↦ hc <| by
    rw [evalEval_polynomialY]
    linear_combination (norm := (rw [negY]; ring1)) hy

/-- The finite-difference identity for the Weierstrass equation: for two points on `W'`, the
product `(y₁ - negY x₂ y₂) * (y₁ - y₂)` is divisible by `x₁ - x₂`, with an explicit cofactor. -/
lemma sub_negY_mul_sub {A : Type*} [CommRing A] {W' : Affine A} {x₁ y₁ x₂ y₂ : A}
    (h₁ : W'.Equation x₁ y₁) (h₂ : W'.Equation x₂ y₂) :
    (y₁ - W'.negY x₂ y₂) * (y₁ - y₂) =
      (x₁ - x₂) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W'.a₂ * (x₁ + x₂) + W'.a₄ - W'.a₁ * y₁) := by
  rw [negY]
  linear_combination (W'.equation_iff x₁ y₁).mp h₁ - (W'.equation_iff x₂ y₂).mp h₂

/-- The congruence level around a `2`-torsion base point: the chord slope is estimated
through the finite-difference identity, whose second factor is congruent to the partial
derivative in `x` (nonvanishing by nonsingularity). -/
private lemma exists_level_sub_mem_of_two_torsion {x₀ y₀ : v.adicCompletion K}
    (h₀ : W.Nonsingular x₀ y₀) (hx₀ : Valued.v x₀ ≤ 1) (hψ0 : y₀ - W.negY x₀ y₀ = 0) :
    ∃ s : ℕ, ∀ {x y : v.adicCompletion K} (h : W.Nonsingular x y),
      Valued.v (x - x₀) ≤ exp (-(s : ℤ)) → Valued.v (y - y₀) ≤ exp (-(s : ℤ)) →
      (.some x y h : W.Point) - .some x₀ y₀ h₀ ∈ filtration hW 0 := by
  have hψ : y₀ = W.negY x₀ y₀ := sub_eq_zero.mp hψ0
  obtain ⟨c, hc⟩ : ∃ c : ℤ,
      Valued.v (W.a₁ * y₀ - (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄)) = exp c := by
    refine ⟨_, (exp_log ?_).symm⟩
    simpa [evalEval_polynomialX] using h₀.evalEval_polynomialX_ne_zero_of_eq_negY hψ
  set s : ℕ := (1 - c).toNat
  refine ⟨s, fun {x y} h hx hy ↦ ?_⟩
  have hsc : 1 - c ≤ (s : ℤ) := Int.self_le_toNat _
  rcases eq_or_ne x x₀ with rfl | hxx
  · obtain rfl : y = y₀ := (W.Y_eq_of_X_eq h.left h₀.left rfl).elim id (·.trans hψ.symm)
    simp
  · have hval := congrArg Valued.v (sub_negY_mul_sub h.left h₀.left)
    rw [map_mul, map_mul, valued_num_of_two_torsion hW hx₀ hc hsc hx hy] at hval
    exact sub_mem_filtration_of_slope h₀ h hxx hx₀ (valued_le_one_of_sub hx hx₀)
      (exp_one_le_valued_slope hxx hsc hy hval)

/-- The congruence level around a non-`2`-torsion base point: the slope numerator is
dominated by `ψ = y₀ - negY x₀ y₀`. -/
private lemma exists_level_sub_mem_of_ne_negY {x₀ y₀ : v.adicCompletion K}
    (h₀ : W.Nonsingular x₀ y₀) (hx₀ : Valued.v x₀ ≤ 1) (hψ0 : y₀ - W.negY x₀ y₀ ≠ 0) :
    ∃ s : ℕ, ∀ {x y : v.adicCompletion K} (h : W.Nonsingular x y),
      Valued.v (x - x₀) ≤ exp (-(s : ℤ)) → Valued.v (y - y₀) ≤ exp (-(s : ℤ)) →
      (.some x y h : W.Point) - .some x₀ y₀ h₀ ∈ filtration hW 0 := by
  obtain ⟨c, hc⟩ : ∃ c : ℤ, Valued.v (y₀ - W.negY x₀ y₀) = exp c :=
    ⟨_, (exp_log (by simpa using hψ0)).symm⟩
  refine ⟨(1 - c).toNat, fun {x y} h hx hy ↦ ?_⟩
  have hlt : Valued.v (y - y₀) < Valued.v (y₀ - W.negY x₀ y₀) := by
    grw [hy, hc, exp_lt_exp]
    lia
  rcases eq_or_ne x x₀ with rfl | hxx
  · obtain rfl : y = y₀ := (W.Y_eq_of_X_eq h.left h₀.left rfl).resolve_right fun hy' ↦ by
      rw [hy', ← neg_sub, Valuation.map_neg] at hlt
      exact hlt.false
    rw [sub_self]
    exact zero_mem _
  refine sub_mem_filtration_of_slope h₀ h hxx hx₀ (valued_le_one_of_sub hx hx₀) ?_
  rw [map_div₀, ← sub_add_sub_cancel y y₀, Valuation.map_add_eq_of_lt_right _ hlt, hc,
    le_div_iff₀ ((Valuation.pos_iff _).mpr (sub_ne_zero.mpr hxx))]
  grw [hx, ← exp_add, exp_le_exp]
  lia

/-- Around each integral point of the curve there is a congruence level `s` such that
every on-curve point congruent to it modulo `𝔪^s` differs from it by an element of the
kernel of reduction. -/
private lemma exists_level_sub_mem {x₀ y₀ : v.adicCompletion K} (h₀ : W.Nonsingular x₀ y₀)
    (hx₀ : Valued.v x₀ ≤ 1) :
    ∃ s : ℕ, ∀ {x y : v.adicCompletion K} (h : W.Nonsingular x y),
      Valued.v (x - x₀) ≤ exp (-(s : ℤ)) → Valued.v (y - y₀) ≤ exp (-(s : ℤ)) →
      (.some x y h : W.Point) - .some x₀ y₀ h₀ ∈ filtration hW 0 := by
  rcases eq_or_ne (y₀ - W.negY x₀ y₀) 0 with hψ0 | hψ0
  · exact exists_level_sub_mem_of_two_torsion h₀ hx₀ hψ0
  · exact exists_level_sub_mem_of_ne_negY h₀ hx₀ hψ0

private lemma sfun_add {n : ℕ} {π : v.adicCompletionIntegers K} (hπ0 : π ≠ 0)
    (θ : W₀.formalGroupLaw.Points ≃+ filtration hW 0) {sfun : filtration hW n →
      v.adicCompletionIntegers K}
    (hsmem : ∀ P, sfun P ∈ maximalIdeal (v.adicCompletionIntegers K))
    (hseq : ∀ P, (θ.symm (AddSubgroup.inclusion (filtration_anti (hW := hW) n.zero_le) P) () :
      v.adicCompletionIntegers K) = π ^ n * sfun P) (P Q : filtration hW n) :
    sfun (P + Q) = MvPSeries.eval (Sum.elim (fun _ : Unit ↦ sfun P) fun _ : Unit ↦ sfun Q)
      (W₀.formalGroupLaw.scaledFC (π ^ n) ()) := by
  refine mul_left_cancel₀ (pow_ne_zero n hπ0) ?_
  calc π ^ n * sfun (P + Q)
      = (θ.symm (AddSubgroup.inclusion (filtration_anti (hW := hW) n.zero_le) (P + Q)) () :
          v.adicCompletionIntegers K) := (hseq _).symm
    _ = W₀.addEval (π ^ n * sfun P) (π ^ n * sfun Q) := by
        rw [map_add, map_add, W₀.add_apply_coe_eq_addEval, hseq, hseq]
    _ = π ^ n * MvPSeries.eval (Sum.elim (fun _ : Unit ↦ sfun P) fun _ : Unit ↦ sfun Q)
          (W₀.formalGroupLaw.scaledFC (π ^ n) ()) :=
        ChabautyColeman.eval_F_eq_mul_eval_scaledFC W₀.formalGroupLaw (π ^ n)
          (hsmem P) (hsmem Q)

private lemma sfun_eval_injective {n : ℕ} {π : v.adicCompletionIntegers K}
    (θ : W₀.formalGroupLaw.Points ≃+ filtration hW 0)
    {lhat ehat : MvPowerSeries Unit (v.adicCompletionIntegers K)}
    (hl0 : MvPowerSeries.constantCoeff lhat = 0)
    (hel : MvPowerSeries.subst (fun _ : Unit ↦ lhat) ehat = MvPowerSeries.X ())
    {sfun : filtration hW n → v.adicCompletionIntegers K}
    (hsmem : ∀ P, sfun P ∈ maximalIdeal (v.adicCompletionIntegers K))
    (hseq : ∀ P, (θ.symm (AddSubgroup.inclusion (filtration_anti (hW := hW) n.zero_le) P) () :
      v.adicCompletionIntegers K) = π ^ n * sfun P) {P Q : filtration hW n}
    (h : MvPSeries.eval (fun _ : Unit ↦ sfun P) lhat
      = MvPSeries.eval (fun _ : Unit ↦ sfun Q) lhat) : P = Q := by
  have h1 := congrArg (fun x ↦ MvPSeries.eval (fun _ : Unit ↦ x) ehat) h
  rw [ChabautyColeman.eval_eval_of_subst_eq_X (hsmem P) hl0 hel,
    ChabautyColeman.eval_eval_of_subst_eq_X (hsmem Q) hl0 hel] at h1
  have h2 : θ.symm (AddSubgroup.inclusion (filtration_anti (hW := hW) n.zero_le) P)
      = θ.symm (AddSubgroup.inclusion (filtration_anti (hW := hW) n.zero_le) Q) := by
    funext i
    cases i
    exact Subtype.ext (by rw [hseq P, hseq Q, h1])
  exact AddSubgroup.inclusion_injective _ (θ.symm.injective h2)

private lemma exists_sfun_eval_eq {n : ℕ} {π : v.adicCompletionIntegers K} (hπ0 : π ≠ 0)
    (hmax : maximalIdeal (v.adicCompletionIntegers K) = Ideal.span {π})
    (θ : W₀.formalGroupLaw.Points ≃+ filtration hW 0)
    (hθ : ∀ (z : W₀.formalGroupLaw.Points) (m : ℕ),
      ((z () : v.adicCompletionIntegers K) ∈
          maximalIdeal (v.adicCompletionIntegers K) ^ (m + 1) ↔
        ((θ z : filtration hW 0) : W.Point) ∈ filtration hW m))
    {lhat ehat : MvPowerSeries Unit (v.adicCompletionIntegers K)}
    (he0 : MvPowerSeries.constantCoeff ehat = 0)
    (hle : MvPowerSeries.subst (fun _ : Unit ↦ ehat) lhat = MvPowerSeries.X ())
    {sfun : filtration hW n → v.adicCompletionIntegers K}
    (hseq : ∀ P, (θ.symm (AddSubgroup.inclusion (filtration_anti (hW := hW) n.zero_le) P) () :
      v.adicCompletionIntegers K) = π ^ n * sfun P)
    {w : v.adicCompletionIntegers K} (hw : w ∈ maximalIdeal (v.adicCompletionIntegers K)) :
    ∃ P : filtration hW n, MvPSeries.eval (fun _ : Unit ↦ sfun P) lhat = w := by
  have hsw : MvPSeries.eval (fun _ : Unit ↦ w) ehat ∈
      maximalIdeal (v.adicCompletionIntegers K) := eval_unit_mem hw he0
  let z : W₀.formalGroupLaw.Points := fun _ ↦
    ⟨π ^ n * MvPSeries.eval (fun _ : Unit ↦ w) ehat, Ideal.mul_mem_left _ _ hsw⟩
  have hz : (z () : v.adicCompletionIntegers K) ∈
      maximalIdeal (v.adicCompletionIntegers K) ^ (n + 1) :=
    pow_succ (maximalIdeal (v.adicCompletionIntegers K)) n ▸
      Ideal.mul_mem_mul (Ideal.pow_mem_pow (hmax ▸ Ideal.mem_span_singleton_self π) n) hsw
  have hsfun : sfun ⟨θ z, (hθ z n).mp hz⟩ = MvPSeries.eval (fun _ : Unit ↦ w) ehat :=
    mul_left_cancel₀ (pow_ne_zero n hπ0) <| (hseq _).symm.trans congr(↑($(θ.symm_apply_apply z) ()))
  exact ⟨_, hsfun ▸ eval_eval_of_subst_eq_X hw he0 hle⟩

@[to_additive]
theorem _root_.IsOfFinOrder.eq_one_of_forall_prime_pow_eq_one {G : Type*} [Monoid G] {x : G}
    (hx : IsOfFinOrder x) (h : ∀ p : ℕ, p.Prime → ∀ y : G, y ^ p = 1 → y = 1) : x = 1 := by
  by_contra hx1
  obtain ⟨q, hq, hqx⟩ := (orderOf x).exists_prime_and_dvd (mt orderOf_eq_one_iff.mp hx1)
  have hord := orderOf_pow_orderOf_div hx.orderOf_pos.ne' hqx
  have hpow := pow_orderOf_eq_one (x ^ (orderOf x / q))
  rw [hord] at hpow
  rw [h q hq _ hpow, orderOf_one] at hord
  exact hq.one_lt.ne hord

/-- **The kernel of reduction is torsion-free** under the standard ramification condition
(Silverman VII.3.1(b)/VII.3.4): if the residue characteristic `p` satisfies
`(p : 𝒪_v) ∉ 𝔪^(p-1)` — that is, `e < p − 1` for the absolute ramification index `e` —
then `E₁(K_v)` contains no nonzero point of finite order.  Consequently the torsion of
`E(K_v)` (and of any subgroup, such as the image of `E(K)`) injects into the reduction
`E(K_v)/E₁(K_v)`. -/
theorem eq_zero_of_isOfFinAddOrder_of_mem_filtration {p : ℕ} (hp : p.Prime)
    (hpmem : (p : v.adicCompletionIntegers K) ∈ maximalIdeal (v.adicCompletionIntegers K))
    (hpram : (p : v.adicCompletionIntegers K) ∉
      maximalIdeal (v.adicCompletionIntegers K) ^ (p - 1))
    {P : W.Point} (hP : P ∈ filtration hW 0) (hord : IsOfFinAddOrder P) : P = 0 := by
  obtain ⟨θ, -⟩ := exists_points_equiv_filtration (hW := hW)
  have hfin : IsOfFinAddOrder (θ.symm ⟨P, hP⟩) :=
    ((Subtype.val_injective.comp θ.injective).isOfFinAddOrder_iff
      (f := (filtration hW 0).subtype.comp θ.toAddMonoidHom)).mp (by simpa)
  have hz : θ.symm ⟨P, hP⟩ = 0 := hfin.eq_zero_of_forall_prime_nsmul_eq_zero fun q hq z hqz ↦ by
    rcases eq_or_ne q p with rfl | hqp
    · exact points_eq_zero_of_nsmul_residueChar hp hpmem hpram hqz
    · exact points_eq_zero_of_nsmul_prime_ne hp hq hpmem hqp hqz
  simpa using congr(((θ $hz : filtration hW 0) : W.Point))

/-- Torsion points of `E(K_v)` with the same image modulo the kernel of reduction agree:
the reduction map is injective on torsion under the ramification condition. -/
theorem isOfFinAddOrder.eq_of_sub_mem_filtration {p : ℕ} (hp : p.Prime)
    (hpmem : (p : v.adicCompletionIntegers K) ∈ maximalIdeal (v.adicCompletionIntegers K))
    (hpram : (p : v.adicCompletionIntegers K) ∉
      maximalIdeal (v.adicCompletionIntegers K) ^ (p - 1))
    {P Q : W.Point} (hP : IsOfFinAddOrder P) (hQ : IsOfFinAddOrder Q)
    (h : P - Q ∈ filtration hW 0) : P = Q :=
  sub_eq_zero.mp (eq_zero_of_isOfFinAddOrder_of_mem_filtration hp hpmem hpram h
    (sub_eq_add_neg P Q ▸ hP.add hQ.neg))

variable [Finite (R ⧸ v.asIdeal)]

/-- Each filtration step has finite index in the previous one: the parameter map modulo
`𝔪^(k+2)` is additive on the `k`-th step (the formal group law is `t₁ + t₂` to first
order) with kernel the next step, and it takes values in a finite quotient. -/
private lemma relIndex_filtration_succ_ne_zero (k : ℕ) :
    (filtration hW (k + 1)).relIndex (filtration hW k) ≠ 0 := by
  obtain ⟨θ, hθ⟩ := exists_points_equiv_filtration (hW := hW)
  let par : filtration hW k →+ W₀.formalGroupLaw.Points :=
    θ.symm.toAddMonoidHom.comp (AddSubgroup.inclusion (filtration_anti (Nat.zero_le k)))
  have hθpar (P : filtration hW k) : ((θ (par P) : filtration hW 0) : W.Point) = P.val := by
    simp [par]
  have hparam (P : filtration hW k) : (par P () : v.adicCompletionIntegers K) ∈
      maximalIdeal (v.adicCompletionIntegers K) ^ (k + 1) :=
    (hθ _ k).mpr (hθpar P ▸ P.prop)
  have := finite_quotient_pow (K := K) (v := v) (k + 2)
  let f : filtration hW k →+ v.adicCompletionIntegers K ⧸
      maximalIdeal (v.adicCompletionIntegers K) ^ (k + 2) :=
    AddMonoidHom.mk' (fun P ↦ Ideal.Quotient.mk _ (par P ())) fun P Q ↦ by
      rw [map_add]
      exact mk_add_param (hparam P) (hparam Q)
  have hker : f.ker = (filtration hW (k + 1)).addSubgroupOf (filtration hW k) := by
    ext P
    rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mk'_apply,
      Ideal.Quotient.eq_zero_iff_mem, hθ _ (k + 1), hθpar]
  rw [AddSubgroup.relIndex, ← hker]
  exact AddSubgroup.FiniteIndex.index_ne_zero

open Topology in
/-- If every point `x` of a compact set `s` has a witness `a` for which `r y a` holds for all `y`
of `s` near `x`, then finitely many witnesses serve all points of `s`. -/
theorem _root_.IsCompact.exists_finite_forall_exists_of_eventually {X α : Type*}
    [TopologicalSpace X] {s : Set X} (hs : IsCompact s) {r : X → α → Prop}
    (h : ∀ x ∈ s, ∃ a, ∀ᶠ y in 𝓝[s] x, r y a) :
    ∃ P : Set α, P.Finite ∧ ∀ x ∈ s, ∃ a ∈ P, r x a := by
  refine hs.induction_on (p := fun t ↦ ∃ P : Set α, P.Finite ∧ ∀ x ∈ t, ∃ a ∈ P, r x a)
    ⟨∅, by simp⟩ (fun _ _ hst ↦ .imp fun _ hP ↦ ⟨hP.1, fun x hx ↦ hP.2 x (hst hx)⟩)
    (fun _ _ ⟨P, hP, hPs⟩ ⟨Q, hQ, hQt⟩ ↦ ⟨P ∪ Q, hP.union hQ, ?_⟩) fun x hx ↦ ?_
  · grind
  · obtain ⟨a, ha⟩ := h x hx
    exact ⟨_, ha, {a}, Set.finite_singleton a, fun _ hy ↦ ⟨a, rfl, hy⟩⟩

/-- Finitely many integral points cover the integral locus of the curve up to elements of
the kernel of reduction (by compactness and the local congruence levels). -/
private lemma exists_finite_integral_cover :
    ∃ P : Set W.Point, P.Finite ∧ ∀ {x y : v.adicCompletion K}
      (h : W.Nonsingular x y), Valued.v x ≤ 1 → Valued.v y ≤ 1 →
      ∃ p ∈ P, (.some x y h : W.Point) - p ∈ filtration hW 0 := by
  obtain ⟨P, hP, hcov⟩ := isCompact_integralPoints (W := W)
    |>.exists_finite_forall_exists_of_eventually
    (r := fun q p ↦ ∀ h : W.Nonsingular q.1 q.2,
      (.some q.1 q.2 h : W.Point) - p ∈ filtration hW 0)
    fun q ⟨hq, hx, _⟩ ↦ by
      have h₀ := (W.equation_iff_nonsingular_of_Δ_ne_zero W.isUnit_Δ.ne_zero).mp hq
      obtain ⟨s, hs⟩ := exists_level_sub_mem h₀ hx
      refine ⟨.some _ _ h₀, mem_nhdsWithin_of_mem_nhds ?_⟩
      filter_upwards [prod_mem_nhds ((isOpen_le_ball q.1 (-s)).mem_nhds (by simp))
        ((isOpen_le_ball q.2 (-s)).mem_nhds (by simp))] with p hp h using hs h hp.1 hp.2
  exact ⟨P, hP, fun h hx hy ↦ (hcov (_, _) ⟨h.1, hx, hy⟩).imp fun _ hp ↦ ⟨hp.1, hp.2 h⟩⟩

/-- The kernel of reduction has finite index in `E(K_v)`: the complement consists of
integral points, which a compactness argument covers by finitely many congruence
neighbourhoods. -/
theorem filtration_zero_finiteIndex (hW : W₀.map (algebraMap (v.adicCompletionIntegers K)
    (v.adicCompletion K)) = W) : (filtration hW 0).FiniteIndex := by
  rw [AddSubgroup.finiteIndex_iff_finite_quotient]
  obtain ⟨P, hPfin, hP⟩ := exists_finite_integral_cover (hW := hW)
  have := hPfin.to_subtype
  refine Finite.of_surjective (α := Option ↥P)
    (fun o ↦ o.elim (0 : W.Point ⧸ filtration hW 0) fun p ↦ QuotientAddGroup.mk p.val)
    fun c ↦ ?_
  obtain ⟨Q, rfl⟩ := QuotientAddGroup.mk_surjective c
  match Q with
  | .zero => exact ⟨none, rfl⟩
  | .some x y h =>
    by_cases hmem : (.some x y h : W.Point) ∈ filtration hW 0
    · exact ⟨none, ((QuotientAddGroup.eq_zero_iff _).mpr hmem).symm⟩
    · have hxpole : ¬ exp (2 : ℤ) ≤ Valued.v x := fun hc ↦ hmem
        ((some_mem_filtration (hW := hW)).mpr (le_trans (exp_le_exp.mpr (by lia)) hc))
      obtain ⟨hxI, hyI⟩ := integral_of_not_mem hW h.left hxpole
      obtain ⟨p, hpP, hd⟩ := hP h hxI hyI
      exact ⟨some ⟨p, hpP⟩, ((QuotientAddGroup.eq_iff_sub_mem).mpr hd).symm⟩

/-- Each step of the valuation filtration on the points of an elliptic curve over `K_v` has
finite index, by induction: each step has finite index in the previous one
(`relIndex_filtration_succ_ne_zero`), and the `0`-th step has finite index in `E(K_v)`. -/
theorem filtration_finiteIndex (hW : W₀.map (algebraMap (v.adicCompletionIntegers K)
    (v.adicCompletion K)) = W) (n : ℕ) : (filtration hW n).FiniteIndex := by
  induction n with
  | zero => exact filtration_zero_finiteIndex hW
  | succ k ih =>
    have h1 : (filtration hW (k + 1)).index ≠ 0 := by
      rw [← AddSubgroup.relIndex_mul_index (filtration_anti (hW := hW) (Nat.le_succ k))]
      exact Nat.mul_ne_zero (relIndex_filtration_succ_ne_zero k) ih.index_ne_zero
    exact ⟨h1⟩

/-- Some step of the valuation filtration on the points of an elliptic curve over `K_v` is
isomorphic to the additive group of `𝒪_v`: for `𝔪^k` past the ramification of the residue
characteristic, the scaled formal logarithm identifies `Ê(𝔪^k)` with `(𝔪^k, +) ≅ (𝒪_v, +)`
(Silverman, IV.6.4). -/
theorem exists_filtration_equiv (hW : W₀.map (algebraMap (v.adicCompletionIntegers K)
    (v.adicCompletion K)) = W) :
    ∃ n, Nonempty (filtration hW n ≃+ v.adicCompletionIntegers K) := by
  obtain ⟨n, π, lhat, ehat, -, hπ0, hmax, hl0, he0, hle, hel, hadd⟩ :=
    exists_scaledLog (v := v) (K := K) W₀.formalGroupLaw
  obtain ⟨θ, hθ⟩ := exists_points_equiv_filtration (hW := hW)
  choose sfun hsmem hseq using fun P : filtration hW n ↦ exists_pi_pow_factor hmax
    ((hθ (θ.symm (AddSubgroup.inclusion (filtration_anti n.zero_le) P)) n).mpr (by simp))
  obtain ⟨E2⟩ := maximalIdeal_addEquiv hπ0 hmax
  refine ⟨n, ⟨(AddEquiv.ofBijective (AddMonoidHom.mk'
    (fun P ↦ ⟨MvPSeries.eval (fun _ : Unit ↦ sfun P) lhat, eval_unit_mem (hsmem P) hl0⟩)
    fun P Q ↦ Subtype.ext ?_) ⟨fun P Q h ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩).trans E2⟩⟩
  · exact congr(MvPSeries.eval (fun _ : Unit ↦ $(sfun_add hπ0 θ hsmem hseq P Q)) lhat).trans
      (eval_scaledFC_add W₀.formalGroupLaw hadd (hsmem P) (hsmem Q))
  · exact sfun_eval_injective θ hl0 hel hsmem hseq (Subtype.ext_iff.mp h)
  · exact (exists_sfun_eval_eq hπ0 hmax θ hθ he0 hle hseq hw).imp fun P ↦ Subtype.ext

end WeierstrassCurve.Affine

namespace WeierstrassCurve.Affine

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  (v : HeightOneSpectrum R) [DecidableEq (v.adicCompletion K)] [CharZero K]
  [Finite (R ⧸ v.asIdeal)] (W : Affine (v.adicCompletion K)) [W.IsElliptic]

open scoped Classical in
/-- The group of points of an elliptic curve over the completion `K_v` (a characteristic-`0`
local field with finite residue field) has a subgroup of finite index that is isomorphic to
the additive group of the valuation ring `𝒪_v`.

This is the structure theorem coming from the formal group of the curve: pass to an
integral model and take a suitable step of the valuation filtration. -/
theorem exists_finiteIndex_addSubgroup_equiv_adicCompletionIntegers :
    ∃ U : AddSubgroup W.Point, U.FiniteIndex ∧ Nonempty (U ≃+ (v.adicCompletionIntegers K)) := by
  obtain ⟨C, W₀, hW⟩ := exists_variableChange_map_eq v W
  obtain ⟨n, ⟨e⟩⟩ := exists_filtration_equiv hW
  refine ⟨(filtration hW n).map (Point.equivVariableChange W C : _ →+ _), ⟨?_⟩, ?_⟩
  · rw [AddSubgroup.index_map_equiv]
    exact (filtration_finiteIndex hW n).index_ne_zero
  · exact ⟨((AddEquiv.addSubgroupMap (Point.equivVariableChange W C) _).symm.trans e)⟩

end WeierstrassCurve.Affine

end

/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

public import EllipticCurves.WeierstrassFormalGroup.ThirdPoint
import all EllipticCurves.WeierstrassFormalGroup.ThirdPoint
import all EllipticCurves.WeierstrassFormalGroup.Chord

/-!
# The formal group law of a Weierstrass curve

Over the fraction field of a domain, the addition series realizes the group law of the curve
`(t, w(t))` (the `Domain` and `Assembly` sections); the universal curve over
`ℤ[A₁, …, A₆]⟦…⟧` then yields associativity (`Universal`). Assembling all the axioms gives
`WeierstrassCurve.formalGroupLaw`, the one-dimensional `ChabautyColeman.FormalGroupLaw` of the
curve, together with the inverse property `subst_inverseSeries_addSeries`.
-/

@[expose] public section

open ChabautyColeman PowerSeries IsDedekindDomain

namespace WeierstrassCurve

section wSeries

variable {O : Type*} [CommRing O] (W : WeierstrassCurve O)

section Chord

open MvPowerSeries

section OnLine

variable {σ : Type*}

section Domain

variable [IsDomain O]

private lemma X_inl_ne_X_inr :
    (MvPowerSeries.X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit) O) ≠
      MvPowerSeries.X (Sum.inr ()) := by
  intro h
  have h1 := congrArg (MvPowerSeries.coeff (Finsupp.single (Sum.inl ()) 1)) h
  simp [MvPowerSeries.coeff_X, Finsupp.single_eq_single_iff] at h1

/-- If a cubic `a t³ + b t² + c t + d` vanishes at two distinct points `x` and `y` of a ring
without zero divisors, then it also vanishes at the third root `z` given by Vieta's formula
`a (x + y + z) = -b`. -/
theorem _root_.cubic_eq_zero_of_cubic_eq_zero_of_ne {R : Type*} [CommRing R] [NoZeroDivisors R]
    {a b c d x y z : R} (hxy : x ≠ y) (hx : a * x ^ 3 + b * x ^ 2 + c * x + d = 0)
    (hy : a * y ^ 3 + b * y ^ 2 + c * y + d = 0) (hz : a * (x + y + z) + b = 0) :
    a * z ^ 3 + b * z ^ 2 + c * z + d = 0 := by
  have h : (x - y) * (a * (x ^ 2 + x * y + y ^ 2) + b * (x + y) + c) = 0 := by
    linear_combination hx - hy
  linear_combination hx + (z - x) * (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hxy) +
    (z - x) * (z - y) * hz

-- the chord `w = l t + n` through the points with parameters `x ≠ y` on the curve
-- `w = t³ + a₁ t w + a₂ t² w + a₃ w² + a₄ t w² + a₆ w³` meets it again at the parameter `z`
private lemma chord_third_root {R : Type*} [CommRing R] [NoZeroDivisors R]
    (W' : WeierstrassCurve R) {l n x y z u : R} (hxy : x ≠ y)
    (hx : l * x + n = x ^ 3 + W'.a₁ * x * (l * x + n) + W'.a₂ * x ^ 2 * (l * x + n) +
      W'.a₃ * (l * x + n) ^ 2 + W'.a₄ * x * (l * x + n) ^ 2 + W'.a₆ * (l * x + n) ^ 3)
    (hy : l * y + n = y ^ 3 + W'.a₁ * y * (l * y + n) + W'.a₂ * y ^ 2 * (l * y + n) +
      W'.a₃ * (l * y + n) ^ 2 + W'.a₄ * y * (l * y + n) ^ 2 + W'.a₆ * (l * y + n) ^ 3)
    (hu : (1 + W'.a₂ * l + W'.a₄ * l ^ 2 + W'.a₆ * l ^ 3) * u = 1)
    (hz : z = -x - y - (W'.a₁ * l + W'.a₂ * n + W'.a₃ * l ^ 2 + 2 * W'.a₄ * l * n +
      3 * W'.a₆ * l ^ 2 * n) * u) :
    l * z + n = z ^ 3 + W'.a₁ * z * (l * z + n) + W'.a₂ * z ^ 2 * (l * z + n) +
      W'.a₃ * (l * z + n) ^ 2 + W'.a₄ * z * (l * z + n) ^ 2 + W'.a₆ * (l * z + n) ^ 3 := by
  set a := 1 + W'.a₂ * l + W'.a₄ * l ^ 2 + W'.a₆ * l ^ 3
  set b := W'.a₁ * l + W'.a₂ * n + W'.a₃ * l ^ 2 + 2 * W'.a₄ * l * n + 3 * W'.a₆ * l ^ 2 * n
  linear_combination -cubic_eq_zero_of_cubic_eq_zero_of_ne (a := a) (b := b) (z := z)
    (c := W'.a₁ * n + 2 * W'.a₃ * l * n + W'.a₄ * n ^ 2 + 3 * W'.a₆ * l * n ^ 2 - l)
    (d := W'.a₃ * n ^ 2 + W'.a₆ * n ^ 3 - n) hxy (by linear_combination -hx)
    (by linear_combination -hy) (by linear_combination a * hz - b * hu)

set_option maxRecDepth 4000 in
/-- Vieta: the chord value at the third root satisfies the Weierstrass equation there. -/
private lemma line_at_thirdRoot :
    W.slopeSeries * W.thirdRootSeries + W.interceptSeries =
      W.mvWStepAt W.thirdRootSeries
        (W.slopeSeries * W.thirdRootSeries + W.interceptSeries) :=
  chord_third_root (W.map MvPowerSeries.C) X_inl_ne_X_inr
    (W.line_left ▸ W.wsAt_rename (fun _ ↦ Sum.inl ()))
    (W.line_right ▸ W.wsAt_rename (fun _ ↦ Sum.inr ()))
    (MvPowerSeries.mul_invOfUnit _ 1 (by simp)) rfl

/-- The third intersection point lies on the chord:
`w(t₃(t₁, t₂)) = λ(t₁, t₂)·t₃(t₁, t₂) + ν(t₁, t₂)`. -/
theorem subst_thirdRootSeries_wSeries :
    MvPowerSeries.subst (fun _ : Unit ↦ W.thirdRootSeries) W.wSeries =
      W.slopeSeries * W.thirdRootSeries + W.interceptSeries := by
  have hfix : MvPowerSeries.subst (fun _ : Unit ↦ W.thirdRootSeries) W.wSeries =
      W.mvWStepAt W.thirdRootSeries
        (MvPowerSeries.subst (fun _ : Unit ↦ W.thirdRootSeries) W.wSeries) := by
    conv_lhs => rw [W.wSeries_eq_wStep]
    rw [show W.wStep W.wSeries = W.wStepAt X W.wSeries from rfl]
    rw [wStepAt, ← MvPowerSeries.coe_substAlgHom W.hasSubst_thirdRootSeries]
    simp only [map_add, map_mul, map_pow]
    rw [MvPowerSeries.coe_substAlgHom W.hasSubst_thirdRootSeries]
    simp only [show (PowerSeries.C : O →+* O⟦X⟧) = MvPowerSeries.C from rfl,
      show (PowerSeries.X : PowerSeries O) = MvPowerSeries.X () from rfl,
      MvPowerSeries.subst_C, MvPowerSeries.subst_X W.hasSubst_thirdRootSeries, mvWStepAt]
  refine W.eq_of_mvWStepAt_fixed (q := W.thirdRootSeries)
    (lowVanish_one W.constantCoeff_thirdRootSeries) ?_ ?_ hfix W.line_at_thirdRoot
  · exact lowVanish_one (MvPowerSeries.constantCoeff_subst_eq_zero W.hasSubst_thirdRootSeries
      (fun _ ↦ W.constantCoeff_thirdRootSeries) W.constantCoeff_wSeries)
  · exact lowVanish_one (by simp)

/-- The on-line identity, along a parameter pair. -/
private lemma pair_online {σ' : Type*} {q₁ q₂ : MvPowerSeries σ' O}
    (h₁ : MvPowerSeries.constantCoeff q₁ = 0) (h₂ : MvPowerSeries.constantCoeff q₂ = 0) :
    MvPowerSeries.subst (fun _ : Unit ↦
        MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.thirdRootSeries)
        W.wSeries =
      MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.slopeSeries *
        MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.thirdRootSeries +
        MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.interceptSeries := by
  have h := congrArg (MvPowerSeries.substAlgHom (hasSubst_pair h₁ h₂))
    W.subst_thirdRootSeries_wSeries
  simp only [map_add, map_mul] at h
  simp only [MvPowerSeries.coe_substAlgHom (hasSubst_pair h₁ h₂)] at h
  rwa [MvPowerSeries.subst_comp_subst_apply W.hasSubst_thirdRootSeries
    (hasSubst_pair h₁ h₂)] at h

variable {σ' : Type*}

/-- `w` composed with a nonzero parameter is nonzero (over a domain). -/
private lemma subst_wSeries_ne_zero {q : MvPowerSeries σ' O}
    (hq : MvPowerSeries.constantCoeff q = 0) (hq0 : q ≠ 0) :
    MvPowerSeries.subst (fun _ : Unit ↦ q) W.wSeries ≠ 0 := by
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero hq
  change PowerSeries.subst q W.wSeries ≠ 0
  rw [W.wSeries_eq_X_pow_three_mul, PowerSeries.subst_mul hs, PowerSeries.subst_pow hs,
    PowerSeries.subst_X hs]
  refine mul_ne_zero (pow_ne_zero 3 hq0) fun h ↦ ?_
  simpa [PowerSeries.constantCoeff_subst_of_constantCoeff_zero hq] using
    congr(MvPowerSeries.constantCoeff $h)

/-- The intercept series does not vanish: its coefficient at `t₁²t₂` is `-1`. -/
private lemma interceptSeries_ne_zero : W.interceptSeries ≠ 0 := by
  intro h
  have h1 := congrArg (MvPowerSeries.coeff
    (Finsupp.single (Sum.inl ()) 2 + Finsupp.single (Sum.inr ()) 1)) h
  rw [map_zero, interceptSeries, map_sub, coeff_rename_single,
    ite_eq_right (by rw [eq_single_iff']; simp),
    show (MvPowerSeries.X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit) O) =
      MvPowerSeries.monomial (Finsupp.single (Sum.inl ()) 1) 1 from rfl,
    MvPowerSeries.coeff_mul_monomial, ite_eq_left (by
      refine Finsupp.le_def.mpr fun s ↦ ?_
      rcases s with u | u <;> simp),
    W.coeff_slopeSeries] at h1
  have h2 : ((Finsupp.single (Sum.inl ()) 2 + Finsupp.single (Sum.inr ()) 1 -
      Finsupp.single (Sum.inl ()) 1 : Unit ⊕ Unit →₀ ℕ)) (Sum.inl ()) = 1 := by
    simp
  have h3 : ((Finsupp.single (Sum.inl ()) 2 + Finsupp.single (Sum.inr ()) 1 -
      Finsupp.single (Sum.inl ()) 1 : Unit ⊕ Unit →₀ ℕ)) (Sum.inr ()) = 1 := by
    simp
  rw [h2, h3, W.coeff_wSeries_three, mul_one] at h1
  simp at h1

/-- Over a domain, if `ι ≠ X`, the intercept of the chord through a point and its formal
inverse vanishes. -/
private lemma pair_X_inverse_intercept_eq_zero
    (hne : W.inverseSeries ≠ (MvPowerSeries.X () : MvPowerSeries Unit O)) :
    MvPowerSeries.subst
        (Sum.elim (fun _ ↦ (MvPowerSeries.X () : MvPowerSeries Unit O)) fun _ ↦ W.inverseSeries)
        W.interceptSeries = 0 :=
  (mul_eq_zero.mp W.pair_X_inverse_intercept_mul).resolve_right (sub_ne_zero.mpr hne)

-- lint: allow omit: helper inside a section that includes h
omit [IsDomain O] in
theorem coeff_three_wSeries_mul (f : PowerSeries O) :
    coeff 3 (W.wSeries * f) = PowerSeries.constantCoeff f := by
  simp [W.wSeries_eq_X_pow_three_mul, mul_assoc, coeff_X_pow_mul']

-- lint: allow omit: helper inside a section that includes h
omit [IsDomain O] in
theorem X_sq_dvd_X_add_inverseSeries :
    (PowerSeries.X : PowerSeries O) ^ 2 ∣ PowerSeries.X + W.inverseSeries := by
  obtain ⟨c, hc⟩ := PowerSeries.X_dvd_iff.mpr
    (show PowerSeries.constantCoeff (1 - PowerSeries.invOfUnit W.uSeries 1) = 0 by simp)
  exact ⟨c, by rw [inverseSeries]; linear_combination PowerSeries.X * hc⟩

-- the second factor of the cubic along the chord through `t` and `ι(t)` does not vanish:
-- otherwise `w·(1 + 1/u) = A·T·(t + ι)·(ι - t)` would have order `≥ 4`, but its `t³`-coefficient
-- is `2`
-- lint: allow omit: helper inside a section that includes h
omit [IsDomain O] in
private lemma pair_X_inverse_cubic_quotient_ne_zero {T Λ : MvPowerSeries Unit O} (h2 : (2 : O) ≠ 0)
    (hT : MvPowerSeries.constantCoeff T = 0)
    (hrel : (1 + MvPowerSeries.C W.a₂ * Λ + MvPowerSeries.C W.a₄ * Λ ^ 2 +
      MvPowerSeries.C W.a₆ * Λ ^ 3) * (T + MvPowerSeries.X () + W.inverseSeries) =
      -(MvPowerSeries.C W.a₁ * Λ + MvPowerSeries.C W.a₃ * Λ ^ 2))
    (hslope : Λ * (W.inverseSeries - MvPowerSeries.X ()) =
      -(W.wSeries * PowerSeries.invOfUnit W.uSeries 1) - W.wSeries) :
    Λ - T ^ 2 - MvPowerSeries.C W.a₁ * Λ * T - MvPowerSeries.C W.a₂ * Λ * T ^ 2 -
      MvPowerSeries.C W.a₃ * Λ ^ 2 * T - MvPowerSeries.C W.a₄ * Λ ^ 2 * T ^ 2 -
      MvPowerSeries.C W.a₆ * Λ ^ 3 * T ^ 2 ≠ 0 := by
  intro hb
  have hcontr : W.wSeries * (PowerSeries.invOfUnit W.uSeries 1 + 1) =
      (1 + MvPowerSeries.C W.a₂ * Λ + MvPowerSeries.C W.a₄ * Λ ^ 2 +
        MvPowerSeries.C W.a₆ * Λ ^ 3) * (T * ((MvPowerSeries.X () + W.inverseSeries) *
        (W.inverseSeries - MvPowerSeries.X ()))) := by
    linear_combination hslope - (W.inverseSeries - MvPowerSeries.X ()) * hb -
      (W.inverseSeries - MvPowerSeries.X ()) * T * hrel
  have hdvd : (PowerSeries.X : PowerSeries O) ^ 4 ∣ T * ((MvPowerSeries.X () + W.inverseSeries) *
      (W.inverseSeries - MvPowerSeries.X ())) := by
    rw [pow_succ', pow_succ]
    exact mul_dvd_mul (PowerSeries.X_dvd_iff.mpr hT) (mul_dvd_mul W.X_sq_dvd_X_add_inverseSeries
      (dvd_sub (PowerSeries.X_dvd_iff.mpr W.constantCoeff_inverseSeries) dvd_rfl))
  have h3 := congr(coeff 3 $hcontr)
  rw [coeff_three_wSeries_mul, PowerSeries.X_pow_dvd_iff.mp (hdvd.mul_left _) 3 (by lia)] at h3
  exact h2 (by simpa [one_add_one_eq_two] using h3)

/-- Over a domain with `2 ≠ 0` and `ι ≠ X`: the third root of the chord through a point
and its formal inverse is `0` (the third intersection point is the point at infinity). -/
private lemma pair_X_inverse_thirdRoot_eq_zero
    (hne : W.inverseSeries ≠ (MvPowerSeries.X () : MvPowerSeries Unit O))
    (h2 : (2 : O) ≠ 0) :
    MvPowerSeries.subst
        (Sum.elim (fun _ ↦ (MvPowerSeries.X () : MvPowerSeries Unit O)) fun _ ↦ W.inverseSeries)
        W.thirdRootSeries = 0 := by
  have h₁ : MvPowerSeries.constantCoeff (MvPowerSeries.X () : MvPowerSeries Unit O) = 0 :=
    MvPowerSeries.constantCoeff_X ()
  have h₂ : MvPowerSeries.constantCoeff (W.inverseSeries : MvPowerSeries Unit O) = 0 :=
    W.constantCoeff_inverseSeries
  have hOL := W.pair_online h₁ h₂
  have hrel := W.pair_T₃_relation h₁ h₂
  have hslope := W.pair_slope_identity h₁ h₂
  have hT := W.pair_thirdRoot_constantCoeff h₁ h₂
  have hfix := W.subst_wSeries_fix hT
  have hw : MvPowerSeries.subst (fun _ : Unit ↦ W.inverseSeries) W.wSeries =
      -(W.wSeries * PowerSeries.invOfUnit W.uSeries 1) := W.subst_inverseSeries_wSeries
  rw [hw, congrFun MvPowerSeries.subst_self] at hslope
  simp only [W.pair_X_inverse_intercept_eq_zero hne, mul_zero, add_zero] at hOL hrel
  rw [hOL, mvWStepAt] at hfix
  refine (mul_eq_zero.mp ?_).resolve_right
    (W.pair_X_inverse_cubic_quotient_ne_zero h2 hT hrel hslope)
  linear_combination hfix

/-- Over a domain with `2 ≠ 0` and `ι ≠ X`: the addition series vanishes at the pair
`(t, ι(t))` — the formal inverse property. -/
private lemma pair_X_inverse_addSeries_eq_zero
    (hne : W.inverseSeries ≠ (MvPowerSeries.X () : MvPowerSeries Unit O))
    (h2 : (2 : O) ≠ 0) :
    MvPowerSeries.subst
        (Sum.elim (fun _ ↦ (MvPowerSeries.X () : MvPowerSeries Unit O)) fun _ ↦ W.inverseSeries)
        W.addSeries = 0 := by
  rw [W.pair_F_eq (MvPowerSeries.constantCoeff_X ()) W.constantCoeff_inverseSeries,
    W.pair_X_inverse_thirdRoot_eq_zero hne h2, zero_mul, neg_zero]

end Domain

section Assembly

/-! ### Assembly: the addition series realizes the group law over the fraction field -/

variable {σ' : Type*} {KK : Type*} [Field KK] [Algebra (MvPowerSeries σ' O) KK]

/-- The base-changed curve over the fraction field of the series ring. -/
private noncomputable def fracCurve (W : WeierstrassCurve O) (σ' : Type*) (KK : Type*)
    [Field KK] [Algebra (MvPowerSeries σ' O) KK] : WeierstrassCurve KK :=
  W.map ((algebraMap (MvPowerSeries σ' O) KK).comp MvPowerSeries.C)

private lemma rho_weierstrass {q : MvPowerSeries σ' O}
    (hq : MvPowerSeries.constantCoeff q = 0) :
    algebraMap (MvPowerSeries σ' O) KK
        (MvPowerSeries.subst (fun _ : Unit ↦ q) W.wSeries) =
      algebraMap (MvPowerSeries σ' O) KK q ^ 3 +
        (fracCurve W σ' KK).a₁ * algebraMap (MvPowerSeries σ' O) KK q *
          algebraMap (MvPowerSeries σ' O) KK
            (MvPowerSeries.subst (fun _ : Unit ↦ q) W.wSeries) +
        (fracCurve W σ' KK).a₂ * algebraMap (MvPowerSeries σ' O) KK q ^ 2 *
          algebraMap (MvPowerSeries σ' O) KK
            (MvPowerSeries.subst (fun _ : Unit ↦ q) W.wSeries) +
        (fracCurve W σ' KK).a₃ * algebraMap (MvPowerSeries σ' O) KK
            (MvPowerSeries.subst (fun _ : Unit ↦ q) W.wSeries) ^ 2 +
        (fracCurve W σ' KK).a₄ * algebraMap (MvPowerSeries σ' O) KK q *
          algebraMap (MvPowerSeries σ' O) KK
            (MvPowerSeries.subst (fun _ : Unit ↦ q) W.wSeries) ^ 2 +
        (fracCurve W σ' KK).a₆ * algebraMap (MvPowerSeries σ' O) KK
            (MvPowerSeries.subst (fun _ : Unit ↦ q) W.wSeries) ^ 3 := by
  have h := congrArg (algebraMap (MvPowerSeries σ' O) KK) (W.subst_wSeries_fix hq)
  simp only [mvWStepAt, map_add, map_mul, map_pow] at h
  exact h

variable [IsDomain O] [IsFractionRing (MvPowerSeries σ' O) KK]

/-- The point of the base-changed curve with parameter `q`. -/
private noncomputable def thetaPoint
    (hΔ : (fracCurve W σ' KK).Δ ≠ 0) {q : MvPowerSeries σ' O}
    (hq : MvPowerSeries.constantCoeff q = 0) (hq0 : q ≠ 0) :
    (fracCurve W σ' KK).toAffine.Point :=
  Affine.Point.some _ _ (chord_point_nonsingular (fracCurve W σ' KK)
    (W.rho_weierstrass hq)
    (fun h ↦ W.subst_wSeries_ne_zero hq hq0 ((IsFractionRing.injective (MvPowerSeries σ' O) KK)
      (by rw [h, map_zero])))
    hΔ)

/-- The third root at a pair is nonzero as soon as the pair intercept is. -/
private lemma pair_thirdRoot_ne_zero {q₁ q₂ : MvPowerSeries σ' O}
    (h₁ : MvPowerSeries.constantCoeff q₁ = 0) (h₂ : MvPowerSeries.constantCoeff q₂ = 0)
    (hN : MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.interceptSeries ≠ 0) :
    MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.thirdRootSeries ≠ 0 := by
  intro h
  have honline := W.pair_online h₁ h₂
  rw [h, show (fun _ : Unit ↦ (0 : MvPowerSeries σ' O)) = 0 from rfl,
    MvPowerSeries.subst_zero_of_constantCoeff_zero W.constantCoeff_wSeries] at honline
  exact hN (by linear_combination -honline)

/-- The parametrized point of `F(q₁, q₂)` is `(T / w(T), (1 - a₁ T - a₃ w(T)) / w(T))`, where
`T` is the third root at the pair `(q₁, q₂)`. -/
private lemma thetaPoint_addSeries_eq_some (hΔ : (fracCurve W σ' KK).Δ ≠ 0)
    {q₁ q₂ : MvPowerSeries σ' O}
    (h₁ : MvPowerSeries.constantCoeff q₁ = 0) (h₂ : MvPowerSeries.constantCoeff q₂ = 0)
    (hF : MvPowerSeries.constantCoeff
      (MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.addSeries) = 0)
    (hF0 : MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.addSeries ≠ 0)
    (h₃ : (fracCurve W σ' KK).toAffine.Nonsingular
      (algebraMap (MvPowerSeries σ' O) KK
          (MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.thirdRootSeries) /
        algebraMap (MvPowerSeries σ' O) KK (MvPowerSeries.subst (fun _ : Unit ↦
          MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.thirdRootSeries) W.wSeries))
      ((1 - (fracCurve W σ' KK).a₁ * algebraMap (MvPowerSeries σ' O) KK
          (MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.thirdRootSeries) -
        (fracCurve W σ' KK).a₃ * algebraMap (MvPowerSeries σ' O) KK (MvPowerSeries.subst
          (fun _ : Unit ↦ MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂))
            W.thirdRootSeries) W.wSeries)) /
        algebraMap (MvPowerSeries σ' O) KK (MvPowerSeries.subst (fun _ : Unit ↦
          MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.thirdRootSeries) W.wSeries))) :
    W.thetaPoint hΔ hF hF0 = Affine.Point.some _ _ h₃ := by
  have hu := congrArg (algebraMap (MvPowerSeries σ' O) KK) (W.pair_u_mul h₁ h₂)
  have hueq := congrArg (algebraMap (MvPowerSeries σ' O) KK) (W.pair_u_eq h₁ h₂)
  simp only [map_mul, map_one, map_sub] at hu hueq
  rw [thetaPoint, Affine.Point.some.injEq, W.pair_wF h₁ h₂, W.pair_F_eq h₁ h₂]
  simp only [map_neg, map_mul, fracCurve, map_a₁, map_a₃, RingHom.comp_apply]
  rw [← hueq, eq_inv_of_mul_eq_one_right hu]
  have hu0 := left_ne_zero_of_mul_eq_one hu
  constructor <;> field

variable [DecidableEq KK] in
/-- The chord addition of parametrized points: `θ(q₁) + θ(q₂) = θ(F(q₁, q₂))`. -/
private lemma thetaPoint_add (hΔ : (fracCurve W σ' KK).Δ ≠ 0)
    {q₁ q₂ : MvPowerSeries σ' O}
    (h₁ : MvPowerSeries.constantCoeff q₁ = 0) (h₂ : MvPowerSeries.constantCoeff q₂ = 0)
    (hq₁0 : q₁ ≠ 0) (hq₂0 : q₂ ≠ 0) (hq₁₂ : q₁ ≠ q₂)
    (hN : MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.interceptSeries ≠ 0)
    (hF : MvPowerSeries.constantCoeff
      (MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.addSeries) = 0)
    (hF0 : MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.addSeries ≠ 0) :
    W.thetaPoint hΔ h₁ hq₁0 + W.thetaPoint hΔ h₂ hq₂0 = W.thetaPoint hΔ hF hF0 := by
  set ρ := algebraMap (MvPowerSeries σ' O) KK
  have hρ0 {x : MvPowerSeries σ' O} (hx : x ≠ 0) : ρ x ≠ 0 :=
    IsFractionRing.to_map_eq_zero_iff.not.mpr hx
  have hs := congrArg ρ (W.pair_slope_identity h₁ h₂)
  have hn := congrArg ρ (W.pair_intercept_identity₁ h₁ h₂)
  have ht := congrArg ρ (W.pair_T₃_relation h₁ h₂)
  have hw := congrArg ρ (W.pair_online h₁ h₂)
  have hA := congrArg ρ (W.pair_A_mul h₁ h₂)
  simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_ofNat] at hs hn ht hw hA
  have hw₁ := hρ0 (W.subst_wSeries_ne_zero h₁ hq₁0)
  have hw₂ := hρ0 (W.subst_wSeries_ne_zero h₂ hq₂0)
  obtain ⟨h₃, hadd⟩ := chord_point_add (fracCurve W σ' KK) (W.rho_weierstrass h₁)
    (W.rho_weierstrass h₂) hs hn ht hw (left_ne_zero_of_mul_eq_one hA) hw₁ hw₂
    (hρ0 (W.subst_wSeries_ne_zero (W.pair_thirdRoot_constantCoeff h₁ h₂)
      (W.pair_thirdRoot_ne_zero h₁ h₂ hN)))
    (fun h ↦ mul_ne_zero (hρ0 hN) (sub_ne_zero.mpr ((IsFractionRing.injective _ KK).ne hq₁₂))
      (by linear_combination h - (ρ q₂ - ρ q₁) * hn + ρ q₁ * hs))
    (chord_point_nonsingular _ (W.rho_weierstrass h₁) hw₁ hΔ)
    (chord_point_nonsingular _ (W.rho_weierstrass h₂) hw₂ hΔ)
  exact hadd.trans (W.thetaPoint_addSeries_eq_some hΔ h₁ h₂ hF hF0 h₃).symm



/-- The point `(q / w, -1 / w)` changes sign when `(q, w)` is replaced by `(-q s, -w s)`, where
`s` is the inverse of `1 - a₁ q - a₃ w`: this is the inverse of the formal group in the
coordinates `z = -x / y`, `w = -1 / y`. -/
lemma chord_point_neg {F : Type*} [Field F] {WF : Affine F} {q w q' w' s : F}
    (hs : (1 - WF.a₁ * q - WF.a₃ * w) * s = 1) (hw0 : w ≠ 0)
    (hq' : q' = -(q * s)) (hw' : w' = -(w * s)) (h : WF.Nonsingular (q / w) (-1 / w))
    (h' : WF.Nonsingular (q' / w') (-1 / w')) :
    Affine.Point.some _ _ h' = -Affine.Point.some _ _ h := by
  subst hq' hw'
  have hs0 : s ≠ 0 := right_ne_zero_of_mul_eq_one hs
  simp only [Affine.Point.neg_some, Affine.Point.some.injEq, Affine.negY]
  constructor
  · field
  · field_simp
    linear_combination -hs

/-- The parametrized point of `ι ∘ q` is the negative of the parametrized point of `q`. -/
private lemma thetaPoint_neg (hΔ : (fracCurve W σ' KK).Δ ≠ 0)
    {q : MvPowerSeries σ' O} (hq : MvPowerSeries.constantCoeff q = 0) (hq0 : q ≠ 0)
    (hi : MvPowerSeries.constantCoeff
      (MvPowerSeries.subst (fun _ : Unit ↦ q) W.inverseSeries) = 0)
    (hi0 : MvPowerSeries.subst (fun _ : Unit ↦ q) W.inverseSeries ≠ 0) :
    W.thetaPoint hΔ hi hi0 = -W.thetaPoint hΔ hq hq0 := by
  have hu := W.single_u_mul hq
  rw [W.single_u_eq hq] at hu
  exact chord_point_neg (by simpa [fracCurve] using congr(algebraMap _ KK $hu))
    ((map_ne_zero_iff _ (IsFractionRing.injective _ KK)).mpr (W.subst_wSeries_ne_zero hq hq0))
    (by simpa using congr(algebraMap _ KK $(W.single_iota_eq hq)))
    (by simpa using congr(algebraMap _ KK $(W.single_wIota hq))) _ _

/-- The parametrized point determines the parameter. -/
private lemma thetaPoint_inj (hΔ : (fracCurve W σ' KK).Δ ≠ 0)
    {q₁ q₂ : MvPowerSeries σ' O}
    (h₁ : MvPowerSeries.constantCoeff q₁ = 0) (h₂ : MvPowerSeries.constantCoeff q₂ = 0)
    (hq₁0 : q₁ ≠ 0) (hq₂0 : q₂ ≠ 0)
    (h : W.thetaPoint hΔ h₁ hq₁0 = W.thetaPoint hΔ h₂ hq₂0) : q₁ = q₂ := by
  classical
  set ρ := algebraMap (MvPowerSeries σ' O) KK with hρ
  have hinj : Function.Injective ρ := IsFractionRing.injective (MvPowerSeries σ' O) KK
  simp only [thetaPoint, Affine.Point.some.injEq] at h
  simp only [← hρ] at h
  have hw₁0 : ρ (MvPowerSeries.subst (fun _ : Unit ↦ q₁) W.wSeries) ≠ 0 := fun hh ↦
    W.subst_wSeries_ne_zero h₁ hq₁0 (hinj (by rw [hh, map_zero]))
  have hw₂0 : ρ (MvPowerSeries.subst (fun _ : Unit ↦ q₂) W.wSeries) ≠ 0 := fun hh ↦
    W.subst_wSeries_ne_zero h₂ hq₂0 (hinj (by rw [hh, map_zero]))
  have hw : ρ (MvPowerSeries.subst (fun _ : Unit ↦ q₁) W.wSeries) =
      ρ (MvPowerSeries.subst (fun _ : Unit ↦ q₂) W.wSeries) := by
    have h2 := h.2
    field_simp at h2
    linear_combination h2
  refine hinj ?_
  have h1 := h.1
  rw [div_eq_div_iff hw₁0 hw₂0, hw] at h1
  exact mul_right_cancel₀ hw₂0 h1

/-- `ι` composed with a nonzero parameter is nonzero (over a domain). -/
private lemma subst_inverseSeries_ne_zero {q : MvPowerSeries σ' O}
    (hq : MvPowerSeries.constantCoeff q = 0) (hq0 : q ≠ 0) :
    MvPowerSeries.subst (fun _ : Unit ↦ q) W.inverseSeries ≠ 0 := by
  rw [W.single_iota_eq hq]
  exact neg_ne_zero.mpr (mul_ne_zero hq0 (right_ne_zero_of_mul_eq_one (W.single_u_mul hq)))

/-- If the pair intercept vanishes, the two parametrized points have the same `x`-coordinate,
so they agree up to sign. -/
private lemma thetaPoint_eq_or_eq_neg_of_intercept_eq_zero (hΔ : (fracCurve W σ' KK).Δ ≠ 0)
    {q₁ q₂ : MvPowerSeries σ' O}
    (h₁ : MvPowerSeries.constantCoeff q₁ = 0) (h₂ : MvPowerSeries.constantCoeff q₂ = 0)
    (hq₁0 : q₁ ≠ 0) (hq₂0 : q₂ ≠ 0)
    (h0 : MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.interceptSeries = 0) :
    W.thetaPoint hΔ h₁ hq₁0 = W.thetaPoint hΔ h₂ hq₂0 ∨
      W.thetaPoint hΔ h₁ hq₁0 = -W.thetaPoint hΔ h₂ hq₂0 := by
  have hinj := IsFractionRing.injective (MvPowerSeries σ' O) KK
  refine Affine.Point.X_eq_iff.mp ?_
  rw [div_eq_div_iff ((map_ne_zero_iff _ hinj).mpr (W.subst_wSeries_ne_zero h₁ hq₁0))
    ((map_ne_zero_iff _ hinj).mpr (W.subst_wSeries_ne_zero h₂ hq₂0)), ← map_mul, ← map_mul]
  have i₁ := W.pair_intercept_identity₁ h₁ h₂
  have i₂ := W.pair_intercept_identity₂ h₁ h₂
  rw [h0] at i₁ i₂
  exact congr(algebraMap _ KK $(by linear_combination q₂ * i₁ - q₁ * i₂))

/-- The pair intercept is nonzero as soon as the two parameters are distinct and not
mutually inverse: otherwise the two parametrized points would have equal `x`-coordinates. -/
private lemma pair_intercept_ne_zero_of_ne (hΔ : (fracCurve W σ' KK).Δ ≠ 0)
    {q₁ q₂ : MvPowerSeries σ' O}
    (h₁ : MvPowerSeries.constantCoeff q₁ = 0) (h₂ : MvPowerSeries.constantCoeff q₂ = 0)
    (hq₁0 : q₁ ≠ 0) (hq₂0 : q₂ ≠ 0) (hne₁ : q₁ ≠ q₂)
    (hne₂ : q₁ ≠ MvPowerSeries.subst (fun _ : Unit ↦ q₂) W.inverseSeries) :
    MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.interceptSeries ≠ 0 := by
  intro h0
  have hi := MvPowerSeries.constantCoeff_subst_eq_zero (hasSubst_single h₂) (fun _ ↦ h₂)
    W.constantCoeff_inverseSeries
  have hi0 := W.subst_inverseSeries_ne_zero h₂ hq₂0
  refine (W.thetaPoint_eq_or_eq_neg_of_intercept_eq_zero hΔ h₁ h₂ hq₁0 hq₂0 h0).elim
    (fun hc ↦ hne₁ (W.thetaPoint_inj hΔ h₁ h₂ hq₁0 hq₂0 hc)) fun hc ↦ hne₂ ?_
  exact W.thetaPoint_inj hΔ h₁ hi hq₁0 hi0 (hc.trans (W.thetaPoint_neg hΔ h₂ hq₂0 hi hi0).symm)

end Assembly

section Universal

/-- The universal Weierstrass curve, over `ℤ[A₁, A₂, A₃, A₄, A₆]`. -/
noncomputable def universal : WeierstrassCurve (MvPolynomial (Fin 5) ℤ) :=
  ⟨MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 3, MvPolynomial.X 4⟩

/-- Every Weierstrass curve is a base change of the universal one. -/
theorem exists_map_universal (W : WeierstrassCurve O) :
    ∃ φ : MvPolynomial (Fin 5) ℤ →+* O, universal.map φ = W := by
  refine ⟨(MvPolynomial.aeval ![W.a₁, W.a₂, W.a₃, W.a₄, W.a₆]).toRingHom, ?_⟩
  ext <;> simp [universal, WeierstrassCurve.map]

private lemma universal_Δ_ne_zero : universal.Δ ≠ 0 := by
  intro h
  have h2 := congrArg (MvPolynomial.aeval (R := ℤ) ![0, 0, 0, -1, 0]).toRingHom h
  rw [map_zero, ← WeierstrassCurve.map_Δ] at h2
  norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, universal, WeierstrassCurve.map] at h2

private lemma X_ne_zero' {σ'' : Type*} {O' : Type*} [CommRing O'] [Nontrivial O'] (s : σ'') :
    (MvPowerSeries.X s : MvPowerSeries σ'' O') ≠ 0 := by
  classical
  intro h0
  have h1 := congrArg (MvPowerSeries.coeff (Finsupp.single s 1)) h0
  simp [MvPowerSeries.coeff_X] at h1

private lemma fracCurve_Δ_ne_zero (σ' KK : Type*) [Field KK] [Algebra (MvPowerSeries σ' O) KK]
    [IsFractionRing (MvPowerSeries σ' O) KK] (hΔ : W.Δ ≠ 0) : (fracCurve W σ' KK).Δ ≠ 0 := by
  rw [fracCurve, WeierstrassCurve.map_Δ]
  exact (map_ne_zero_iff ((algebraMap (MvPowerSeries σ' O) KK).comp MvPowerSeries.C)
    ((IsFractionRing.injective _ KK).comp MvPowerSeries.C_injective)).mpr hΔ

theorem _root_.MvPowerSeries.subst_subst_eq_zero {R σ₁ σ₂ σ₃ : Type*} [CommRing R]
    {b : σ₁ → MvPowerSeries σ₂ R} {a : σ₂ → MvPowerSeries σ₃ R} (hb : MvPowerSeries.HasSubst b)
    (ha : MvPowerSeries.HasSubst a) (hab : ∀ s, MvPowerSeries.subst a (b s) = 0)
    {f : MvPowerSeries σ₁ R} (hf : MvPowerSeries.constantCoeff f = 0) :
    MvPowerSeries.subst a (MvPowerSeries.subst b f) = 0 := by
  rw [MvPowerSeries.subst_comp_subst_apply hb ha, funext hab]
  exact MvPowerSeries.subst_zero_of_constantCoeff_zero hf

theorem constantCoeff_subst_pair_addSeries {σ' : Type*} {q₁ q₂ : MvPowerSeries σ' O}
    (h₁ : MvPowerSeries.constantCoeff q₁ = 0) (h₂ : MvPowerSeries.constantCoeff q₂ = 0) :
    MvPowerSeries.constantCoeff
      (MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) fun _ ↦ q₂) W.addSeries) = 0 :=
  MvPowerSeries.constantCoeff_subst_eq_zero (hasSubst_pair h₁ h₂)
    (by rintro (j | j) <;> simpa) W.constantCoeff_addSeries

/-- A substitution sending `q₁` to `X` and `q₂` to `0` sends `F(q₁, q₂)` to `F(X, 0) = X`
(`WeierstrassCurve.subst_unitR_addSeries`). -/
theorem subst_subst_addSeries_eq_X {σ' : Type*} {q₁ q₂ : MvPowerSeries σ' O}
    {a : σ' → MvPowerSeries Unit O} (ha : MvPowerSeries.HasSubst a)
    (h₁ : MvPowerSeries.constantCoeff q₁ = 0) (h₂ : MvPowerSeries.constantCoeff q₂ = 0)
    (ha₁ : MvPowerSeries.subst a q₁ = PowerSeries.X) (ha₂ : MvPowerSeries.subst a q₂ = 0) :
    MvPowerSeries.subst a (MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) fun _ ↦ q₂) W.addSeries) =
      PowerSeries.X := by
  rw [MvPowerSeries.subst_comp_subst_apply (hasSubst_pair h₁ h₂) ha]
  convert W.subst_unitR_addSeries using 2
  ext (_ | _) : 1
  exacts [ha₁, ha₂]

theorem subst_addSeries_ne_zero_of_subst_eq_X [Nontrivial O] {σ' : Type*}
    {q₁ q₂ : MvPowerSeries σ' O} {a : σ' → MvPowerSeries Unit O} (ha : MvPowerSeries.HasSubst a)
    (h₁ : MvPowerSeries.constantCoeff q₁ = 0) (h₂ : MvPowerSeries.constantCoeff q₂ = 0)
    (ha₁ : MvPowerSeries.subst a q₁ = PowerSeries.X) (ha₂ : MvPowerSeries.subst a q₂ = 0) :
    MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) fun _ ↦ q₂) W.addSeries ≠ 0 :=
  ne_zero_of_map (f := MvPowerSeries.substAlgHom ha)
    (by simp [W.subst_subst_addSeries_eq_X ha h₁ h₂ ha₁ ha₂])

/-- The chord addition `θ(q₁) + θ(q₂) = θ(F(q₁, q₂))` for parameters separated by a
substitution `a` with `a(q₁) = X` and `a(q₂) = 0`: it shows `q₁ ≠ q₂` and `q₁ ≠ ι(q₂)`, hence
that the intercept does not vanish. -/
private lemma thetaPoint_add_of_subst_eq_X [IsDomain O] {σ' KK : Type*} [Field KK]
    [Algebra (MvPowerSeries σ' O) KK] [IsFractionRing (MvPowerSeries σ' O) KK] [DecidableEq KK]
    (hΔ : (fracCurve W σ' KK).Δ ≠ 0) {q₁ q₂ : MvPowerSeries σ' O}
    (h₁ : MvPowerSeries.constantCoeff q₁ = 0) (h₂ : MvPowerSeries.constantCoeff q₂ = 0)
    (hq₁0 : q₁ ≠ 0) (hq₂0 : q₂ ≠ 0) {a : σ' → MvPowerSeries Unit O}
    (ha : MvPowerSeries.HasSubst a) (ha₁ : MvPowerSeries.subst a q₁ = PowerSeries.X)
    (ha₂ : MvPowerSeries.subst a q₂ = 0) :
    W.thetaPoint hΔ h₁ hq₁0 + W.thetaPoint hΔ h₂ hq₂0 =
      W.thetaPoint hΔ (W.constantCoeff_subst_pair_addSeries h₁ h₂)
        (W.subst_addSeries_ne_zero_of_subst_eq_X ha h₁ h₂ ha₁ ha₂) := by
  have hne : q₁ ≠ q₂ := ne_of_apply_ne (MvPowerSeries.subst a) (by simp [ha₁, ha₂])
  have hι : q₁ ≠ MvPowerSeries.subst (fun _ : Unit ↦ q₂) W.inverseSeries :=
    ne_of_apply_ne (MvPowerSeries.subst a) (by
      simp [ha₁, MvPowerSeries.subst_subst_eq_zero (hasSubst_single h₂) ha (fun _ ↦ ha₂)
        W.constantCoeff_inverseSeries])
  exact W.thetaPoint_add hΔ h₁ h₂ hq₁0 hq₂0 hne
    (W.pair_intercept_ne_zero_of_ne hΔ h₁ h₂ hq₁0 hq₂0 hne hι) _ _

/-- Associativity `F(F(q₁, q₂), q₃) = F(q₁, F(q₂, q₃))` for a curve over a domain with
`Δ ≠ 0` and parameters separated by two substitutions: all four chord additions are defined, and
`WeierstrassCurve.thetaPoint_inj` identifies the two sides. -/
private lemma assoc_subst_pair_addSeries [IsDomain O] (hΔ : W.Δ ≠ 0) {σ' : Type*}
    {q₁ q₂ q₃ : MvPowerSeries σ' O} (h₁ : MvPowerSeries.constantCoeff q₁ = 0)
    (h₂ : MvPowerSeries.constantCoeff q₂ = 0) (h₃ : MvPowerSeries.constantCoeff q₃ = 0)
    (hq₃0 : q₃ ≠ 0) {a b : σ' → MvPowerSeries Unit O} (ha : MvPowerSeries.HasSubst a)
    (hb : MvPowerSeries.HasSubst b) (ha₁ : MvPowerSeries.subst a q₁ = PowerSeries.X)
    (ha₂ : MvPowerSeries.subst a q₂ = 0) (ha₃ : MvPowerSeries.subst a q₃ = 0)
    (hb₂ : MvPowerSeries.subst b q₂ = PowerSeries.X) (hb₃ : MvPowerSeries.subst b q₃ = 0) :
    MvPowerSeries.subst (Sum.elim (fun _ ↦ MvPowerSeries.subst
      (Sum.elim (fun _ ↦ q₁) fun _ ↦ q₂) W.addSeries) fun _ ↦ q₃) W.addSeries =
    MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) fun _ ↦ MvPowerSeries.subst
      (Sum.elim (fun _ ↦ q₂) fun _ ↦ q₃) W.addSeries) W.addSeries := by
  classical
  have hK := W.fracCurve_Δ_ne_zero σ' (FractionRing (MvPowerSeries σ' O)) hΔ
  have hq₁0 : q₁ ≠ 0 := ne_zero_of_map (f := MvPowerSeries.substAlgHom ha) (by simp [ha₁])
  have hq₂0 : q₂ ≠ 0 := ne_zero_of_map (f := MvPowerSeries.substAlgHom hb) (by simp [hb₂])
  have e₁₂ := W.thetaPoint_add_of_subst_eq_X hK h₁ h₂ hq₁0 hq₂0 ha ha₁ ha₂
  have e₂₃ := W.thetaPoint_add_of_subst_eq_X hK h₂ h₃ hq₂0 hq₃0 hb hb₂ hb₃
  have eL := W.thetaPoint_add_of_subst_eq_X hK (W.constantCoeff_subst_pair_addSeries h₁ h₂) h₃
    (W.subst_addSeries_ne_zero_of_subst_eq_X ha h₁ h₂ ha₁ ha₂) hq₃0 ha
    (W.subst_subst_addSeries_eq_X ha h₁ h₂ ha₁ ha₂) ha₃
  have eR := W.thetaPoint_add_of_subst_eq_X hK h₁ (W.constantCoeff_subst_pair_addSeries h₂ h₃)
    hq₁0 (W.subst_addSeries_ne_zero_of_subst_eq_X hb h₂ h₃ hb₂ hb₃) ha ha₁
    (MvPowerSeries.subst_subst_eq_zero (hasSubst_pair h₂ h₃) ha (by rintro (_ | _) <;> assumption)
      W.constantCoeff_addSeries)
  exact W.thetaPoint_inj hK _ _ _ _ (by rw [← eL, ← e₁₂, ← eR, ← e₂₃, add_assoc])

/-- Associativity of the addition series for the universal Weierstrass curve. It is proved by
identifying the addition series with the group law of the curve (elliptic, since `Δ ≠ 0`) over
the fraction field of `ℤ[A₁, …, A₆]⟦t₁, t₂, t₃⟧`. -/
theorem assoc_addSeries_universal :
    MvPowerSeries.subst (assocLeftFam (fun _ : Unit ↦ universal.addSeries))
      universal.addSeries =
    MvPowerSeries.subst (assocRightFam (fun _ : Unit ↦ universal.addSeries))
      universal.addSeries := by
  have hc (s : Unit ⊕ Unit ⊕ Unit) := MvPowerSeries.constantCoeff_X (R := MvPolynomial (Fin 5) ℤ) s
  have hχ (s : Unit ⊕ Unit ⊕ Unit) : MvPowerSeries.HasSubst
      (Pi.single s PowerSeries.X : _ → PowerSeries (MvPolynomial (Fin 5) ℤ)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun t ↦ by
      rw [Pi.single_apply]
      split_ifs
      exacts [PowerSeries.constantCoeff_X, map_zero _]
  refine (universal.assoc_subst_pair_addSeries universal_Δ_ne_zero (hc (.inl ()))
    (hc (.inr (.inl ()))) (hc (.inr (.inr ()))) (X_ne_zero' _) (hχ (.inl ()))
    (hχ (.inr (.inl ()))) ?_ ?_ ?_ ?_ ?_ :) <;> simp [MvPowerSeries.subst_X (hχ _)]

/-- Associativity of the addition series, for any Weierstrass curve, by reduction to the
universal one. -/
theorem assoc_addSeries (W : WeierstrassCurve O) :
    MvPowerSeries.subst (assocLeftFam (fun _ : Unit ↦ W.addSeries)) W.addSeries =
      MvPowerSeries.subst (assocRightFam (fun _ : Unit ↦ W.addSeries)) W.addSeries := by
  obtain ⟨φ, rfl⟩ := exists_map_universal W
  have h := congrArg (MvPowerSeries.map φ) assoc_addSeries_universal
  rw [MvPowerSeries.map_subst universal.hasSubst_assocLeftFam_addSeries,
    MvPowerSeries.map_subst universal.hasSubst_assocRightFam_addSeries,
    universal.map_assocLeftFam_addSeries φ, universal.map_assocRightFam_addSeries φ,
    universal.map_addSeries φ] at h
  exact h

private lemma universal_inverseSeries_ne_X :
    universal.inverseSeries ≠
      (MvPowerSeries.X () : MvPowerSeries Unit (MvPolynomial (Fin 5) ℤ)) := by
  intro h
  have h1 := congrArg (PowerSeries.coeff 1) h
  rw [show universal.inverseSeries =
      -(PowerSeries.X * PowerSeries.invOfUnit universal.uSeries 1) from rfl, map_neg,
    show (1 : ℕ) = 0 + 1 from rfl, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_invOfUnit,
    show (MvPowerSeries.X () : MvPowerSeries Unit (MvPolynomial (Fin 5) ℤ)) = PowerSeries.X
      from rfl, PowerSeries.coeff_one_X, inv_one, Units.val_one] at h1
  have h2 := congrArg (MvPolynomial.eval (0 : Fin 5 → ℤ)) h1
  rw [map_neg, map_one] at h2
  exact absurd h2 (by decide)

/-- The formal inverse property `F(t, ι(t)) = 0`: the addition series vanishes along the
pair `(t, ι(t))`, for any Weierstrass curve — proved for the universal curve via the chord
geometry (the chord through a point and its inverse has intercept `0`, so its third root
is `0` by Vieta) and transported by naturality. -/
theorem subst_inverseSeries_addSeries (W : WeierstrassCurve O) :
    MvPowerSeries.subst
        (Sum.elim (fun _ ↦ (MvPowerSeries.X () : MvPowerSeries Unit O)) fun _ ↦ W.inverseSeries)
        W.addSeries = 0 := by
  obtain ⟨φ, rfl⟩ := exists_map_universal W
  have h := congrArg (MvPowerSeries.map φ) (universal.pair_X_inverse_addSeries_eq_zero
    universal_inverseSeries_ne_X (by norm_num))
  rw [map_zero, MvPowerSeries.map_subst (hasSubst_pair (MvPowerSeries.constantCoeff_X ())
    universal.constantCoeff_inverseSeries), universal.map_addSeries φ] at h
  rw [show (fun s ↦ MvPowerSeries.map φ ((Sum.elim (fun _ ↦ (MvPowerSeries.X () :
      MvPowerSeries Unit (MvPolynomial (Fin 5) ℤ))) fun _ ↦ universal.inverseSeries) s)) =
      Sum.elim (fun _ ↦ (MvPowerSeries.X () : MvPowerSeries Unit O))
        fun _ ↦ (universal.map φ).inverseSeries from funext fun s ↦ by
      rcases s with u | u
      · exact MvPowerSeries.map_X φ ()
      · exact universal.map_inverseSeries φ] at h
  exact h

end Universal

end OnLine

end Chord

/-- The formal group law of a Weierstrass curve: the power series `F(t₁, t₂)` giving the
`t`-coordinate of the sum of the points with parameters `t₁`, `t₂` on the curve
`(t, w(t))`, via the chord construction (Silverman, IV.1.1). One-dimensional, so the index
type is `Unit`. Associativity is proved via the group law of the universal curve over the
fraction field of `ℤ[A₁, …, A₆]⟦t₁, t₂, t₃⟧`. -/
noncomputable def formalGroupLaw (W : WeierstrassCurve O) : FormalGroupLaw O Unit where
  F := fun _ ↦ W.addSeries
  zero_constantCoeff := fun _ ↦ W.constantCoeff_addSeries
  add_zero' := fun _ ↦ W.subst_unitR_addSeries
  zero_add' := fun _ ↦ W.subst_unitL_addSeries
  assoc' := fun _ ↦ W.assoc_addSeries
  comm' := fun _ ↦ by
    rw [show (fun s : Unit ⊕ Unit ↦ (MvPowerSeries.X s.swap : MvPowerSeries (Unit ⊕ Unit) O))
        = (MvPowerSeries.X ∘ Sum.swap) from rfl, ← MvPowerSeries.rename_eq_subst]
    exact W.rename_swap_addSeries



end wSeries

end WeierstrassCurve

end

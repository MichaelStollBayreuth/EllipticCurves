/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

public import EllipticCurves.Mathlib.Chabauty.FormalGroupLaw.Log
public import EllipticCurves.Mathlib.Chabauty.FormalGroupLaw.Scaled
public import EllipticCurves.Mathlib.Chabauty.MvPSeries
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion

import EllipticCurves.Mathlib.AdicCompletionExtension
import EllipticCurves.Mathlib.Chabauty.FormalGroupLaw.Invariance
import EllipticCurves.Mathlib.Chabauty.LocalRing
import EllipticCurves.Mathlib.Chabauty.MvPowerSeriesComp
import EllipticCurves.Mathlib.Chabauty.MvPowerSeriesPDeriv

/-!
# The scaled formal logarithm of a formal group law

This file applies the `c`-scaled formal group law `ChabautyColeman.FormalGroupLaw.scaledF`
(`F(cX, cY)/c`) and the additivity of the scaled logarithm
(`ChabautyColeman.FormalGroupLaw.subst_scaledF_of_map_eq_rescale`), both from
`EllipticCurves.Mathlib.Chabauty.FormalGroupLaw.Scaled`, to the valuation ring `𝒪_v` of the
completion of a global field at a finite place. For `c` a nonzero multiple of the residue
characteristic `p`, for example `c = π^e` with `π` a uniformizer of `𝒪_v` and `e` at least the
absolute ramification index, the scaled logarithm has integral coefficients (`WeierstrassCurve` is
not needed here; this works for any formal group law over `𝒪_v`), with linear coefficient `1`, so
it has an integral compositional inverse (`MvPowerSeries.invSubst`): this is
`ChabautyColeman.exists_scaledLog`. Evaluation at points of the maximal ideal then produces a
group isomorphism onto `(𝔪, +)` that preserves the powers of `𝔪`
(`ChabautyColeman.eval_unit_mem_pow_iff_of_subst_eq_X`).
-/

@[expose] public section

open MvPowerSeries IsLocalRing

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R)

/-- The topology on `𝒪_v` is the `𝔪`-adic topology; this activates the `p`-adic kit. -/
instance factIsAdic_adicCompletionIntegers :
    Fact (IsAdic (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))) :=
  ⟨v.isAdic_maximalIdeal_adicCompletionIntegers⟩

end IsDedekindDomain.HeightOneSpectrum

namespace ChabautyColeman

namespace FormalGroupLaw

/-! ### The multiplication-by-`m` series -/

section MulSeries

variable {O : Type*} [CommRing O] (Φ : FormalGroupLaw O Unit)

/-- The multiplication-by-`m` series of a one-parameter formal group law:
`ψ_0 = 0` and `ψ_{m+1} = F(X, ψ_m)`. -/
noncomputable def mulSeries : ℕ → MvPowerSeries Unit O
  | 0 => 0
  | m + 1 => MvPowerSeries.subst
      (Sum.elim (fun _ : Unit ↦ (X () : MvPowerSeries Unit O)) fun _ : Unit ↦ mulSeries m)
      (Φ.F ())

theorem mulSeries_zero : Φ.mulSeries 0 = 0 := rfl

theorem mulSeries_succ (m : ℕ) : Φ.mulSeries (m + 1) = MvPowerSeries.subst
    (Sum.elim (fun _ : Unit ↦ (X () : MvPowerSeries Unit O)) fun _ : Unit ↦ Φ.mulSeries m)
    (Φ.F ()) := rfl

theorem constantCoeff_mulSeries (m : ℕ) : constantCoeff (Φ.mulSeries m) = 0 := by
  induction m with
  | zero => rw [mulSeries_zero, map_zero]
  | succ m ih =>
    have h0 : ∀ i : Unit ⊕ Unit, constantCoeff (Sum.elim (fun _ : Unit ↦
        (X () : MvPowerSeries Unit O)) (fun _ : Unit ↦ Φ.mulSeries m) i) = 0 := by
      rintro (u | u)
      · exact constantCoeff_X ()
      · exact ih
    rw [mulSeries_succ]
    exact constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero h0) h0
      (Φ.zero_constantCoeff ())

theorem hasSubst_mulSeries_pair (m : ℕ) : MvPowerSeries.HasSubst
    (Sum.elim (fun _ : Unit ↦ (X () : MvPowerSeries Unit O)) fun _ : Unit ↦ Φ.mulSeries m) :=
  hasSubst_of_constantCoeff_zero (by
    rintro (u | u)
    · exact constantCoeff_X ()
    · exact Φ.constantCoeff_mulSeries m)

theorem hasSubst_mulSeries (m : ℕ) :
    MvPowerSeries.HasSubst (fun _ : Unit ↦ Φ.mulSeries m) :=
  hasSubst_of_constantCoeff_zero fun _ ↦ Φ.constantCoeff_mulSeries m

theorem map_mulSeries {O' : Type*} [CommRing O'] (f : O →+* O') (m : ℕ) :
    MvPowerSeries.map f (Φ.mulSeries m) = (Φ.map f).mulSeries m := by
  induction m with
  | zero => rw [mulSeries_zero, mulSeries_zero, map_zero]
  | succ m ih =>
    rw [mulSeries_succ, mulSeries_succ, map_subst (Φ.hasSubst_mulSeries_pair m)]
    congr 1
    funext i
    rcases i with u | u
    · exact MvPowerSeries.map_X f _
    · exact ih

end MulSeries

/-! ### The logarithm of the multiplication series and its derivative -/

section LogMul

variable {K : Type*} [Field K] [CharZero K] (Φ : FormalGroupLaw K Unit)

/-- The formal logarithm turns the multiplication-by-`m` series into `m • log`. -/
theorem subst_mulSeries_log (m : ℕ) :
    MvPowerSeries.subst (fun _ : Unit ↦ Φ.mulSeries m) (Φ.log ()) = m • Φ.log () := by
  induction m with
  | zero =>
    rw [mulSeries_zero, zero_smul]
    exact subst_zero_of_constantCoeff_zero (Φ.constantCoeff_log ())
  | succ m ih =>
    have hpair := Φ.hasSubst_mulSeries_pair m
    rw [succ_nsmul', ← ih, mulSeries_succ, ← subst_comp_subst_apply Φ.hasSubst_F hpair,
      Φ.log_subst_F, subst_add hpair, ← Function.comp_def X Sum.inl, ← Function.comp_def X Sum.inr,
      ← rename_eq_subst, ← rename_eq_subst, subst_rename _ hpair, subst_rename _ hpair,
      Sum.elim_comp_inl, Sum.elim_comp_inr, subst_self, id_eq]

/-- Differentiating the logarithm identity: `(M⁻¹ ∘ ψ_m) · ψ_m′ = m • M⁻¹`. -/
theorem subst_mulSeries_diffInv_mul_pderiv (m : ℕ) :
    MvPowerSeries.subst (fun _ : Unit ↦ Φ.mulSeries m) (Φ.diffMatrix⁻¹ () ()) *
        pderiv () (Φ.mulSeries m) =
      m • Φ.diffMatrix⁻¹ () () := by
  have h := congrArg (pderiv ()) (Φ.subst_mulSeries_log m)
  rw [map_nsmul, pderiv_subst (Φ.hasSubst_mulSeries m), Φ.pderiv_log] at h
  simp only [Finset.univ_unique, Finset.sum_singleton, Φ.pderiv_log] at h
  exact h

end LogMul

end FormalGroupLaw

/-! ### The scaled integral logarithm over the valuation ring of a completion -/

section AdicScaledLog

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] {v : HeightOneSpectrum R}

private lemma coe_injective :
    Function.Injective
      (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) :=
  fun _ _ h ↦ Subtype.ext h

/-- The valuation of a nonzero element of the maximal ideal is `exp (-e)` for some
`e ≥ 1`. -/
theorem exists_valued_eq_exp_neg {x : v.adicCompletionIntegers K}
    (hx : x ∈ maximalIdeal (v.adicCompletionIntegers K)) (hx0 : x ≠ 0) :
    ∃ e : ℕ, 1 ≤ e ∧ Valued.v (x : v.adicCompletion K) = exp (-(e : ℤ)) := by
  have hv0 : Valued.v (x : v.adicCompletion K) ≠ 0 := by simpa using hx0
  obtain ⟨m, hm⟩ : ∃ m : ℤ, Valued.v (x : v.adicCompletion K) = exp m := ⟨_, (exp_log hv0).symm⟩
  have hle := (v.mem_maximalIdeal_pow_iff (K := K) (x := x) (n := 1)).mp (by rwa [pow_one])
  rw [hm, exp_le_exp] at hle
  push_cast at hle
  exact ⟨(-m).toNat, by lia, by rw [hm]; congr 1; lia⟩

/-- The coefficient of `lhat` in degree `n` is, over the completion, `c ^ (n - 1)` times that of
the logarithm of `Φ`: `lhat` is that logarithm with `X` scaled by `c`, divided by `c`. -/
private def IsScaledLog (c : v.adicCompletionIntegers K)
    (Φ : FormalGroupLaw (v.adicCompletionIntegers K) Unit)
    (lhat : MvPowerSeries Unit (v.adicCompletionIntegers K)) : Prop :=
  ∀ d : Unit →₀ ℕ, ((coeff d lhat : v.adicCompletionIntegers K) : v.adicCompletion K) =
    (c : v.adicCompletion K) ^ (d.degree - 1) *
      coeff d ((Φ.map (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K))).log ())

open FormalGroupLaw in
/-- The logarithm scaled by a multiple `c` of `p` has integral coefficients: `c ^ (n - 1) · λ_n`
has valuation at most `1`, since the only denominators of `λ_n` are `p`-powers with exponent
`v_p(n) ≤ n - 1`. -/
private lemma exists_integral_scaled_log {p : ℕ} {c : v.adicCompletionIntegers K} (hp : p.Prime)
    (hpmem : (p : v.adicCompletionIntegers K) ∈ maximalIdeal (v.adicCompletionIntegers K))
    (hpc : (p : v.adicCompletionIntegers K) ∣ c)
    (Φ : FormalGroupLaw (v.adicCompletionIntegers K) Unit) :
    ∃ lhat, IsScaledLog c Φ lhat := by
  have hint (d : Unit →₀ ℕ) :
      Valued.v ((c : v.adicCompletion K) ^ (d.degree - 1) *
        coeff d ((Φ.map (algebraMap (v.adicCompletionIntegers K)
          (v.adicCompletion K))).log ())) ≤ 1 := by
    rcases eq_or_ne d.degree 0 with h0 | hd
    · simp [(Finsupp.degree_eq_zero_iff d).mp h0, constantCoeff_log]
    obtain ⟨b, hb⟩ := Φ.coeff_log_map_padic hp hpmem (algebraMap _ (v.adicCompletion K)) () d
    refine le_trans ?_ (congr(Valued.v $hb).trans_le b.prop)
    rw [map_mul, map_mul, map_pow, map_pow]
    exact mul_le_mul_left ((pow_le_pow_left' ((Valuation.valuationSubring.integers _).le_of_dvd
      hpc) _).trans (pow_le_pow_right_of_le_one' (p : v.adicCompletionIntegers K).prop
        (Nat.le_sub_one_of_lt (Nat.multiplicity_lt_self hd)))) _
  exact ⟨fun d ↦ ⟨_, hint d⟩, fun d ↦ rfl⟩

private lemma unit_finsupp_of_degree_le_one {d : Unit →₀ ℕ} (h : d.degree ≤ 1) :
    d = 0 ∨ d = Finsupp.single () 1 := by
  have hd : d = Finsupp.single () (d ()) := Finsupp.ext fun i ↦ by cases i; simp
  rw [hd, Finsupp.degree_single] at h
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | h1
  · exact .inl (by rw [hd, h0, Finsupp.single_zero])
  · exact .inr (by rw [hd, h1])

section ScaledPackage

variable {c : v.adicCompletionIntegers K}
  {Φ : FormalGroupLaw (v.adicCompletionIntegers K) Unit}
  {lhat : MvPowerSeries Unit (v.adicCompletionIntegers K)}

open FormalGroupLaw in
private lemma constantCoeff_of_isScaledLog (hl : IsScaledLog c Φ lhat) :
    constantCoeff lhat = 0 := by
  have h := hl 0
  rw [map_zero Finsupp.degree, coeff_zero_eq_constantCoeff_apply,
    coeff_zero_eq_constantCoeff_apply, constantCoeff_log, mul_zero] at h
  exact Subtype.ext (by push_cast; exact h)

open FormalGroupLaw in
private lemma coeff_single_of_isScaledLog (hl : IsScaledLog c Φ lhat) :
    coeff (Finsupp.single () 1) lhat = 1 := by
  have h := hl (Finsupp.single () 1)
  rw [Finsupp.degree_single, Nat.sub_self, pow_zero, one_mul, coeff_single_log] at h
  simp only [ite_eq_left] at h
  exact Subtype.ext (by push_cast; exact h)

/-- The scaled logarithm has zero constant term and linear term `X`, so `lhat - X` has order at
least `2`; this is the hypothesis of the compositional-inverse machinery. -/
private lemma sub_X_of_isScaledLog (hl : IsScaledLog c Φ lhat) (i : Unit) :
    2 ≤ ((fun _ : Unit ↦ lhat) i - X i).order := by
  refine nat_le_order fun d hd ↦ ?_
  rcases unit_finsupp_of_degree_le_one (Nat.le_of_lt_succ hd) with rfl | rfl
  · rw [map_sub, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_of_isScaledLog hl, constantCoeff_X, sub_zero]
  · rw [map_sub, coeff_single_of_isScaledLog hl, MvPowerSeries.coeff_X,
      ite_eq_left (by cases i; rfl), sub_self]

open FormalGroupLaw in
/-- The `c`-multiple of the integral scaled logarithm `lhat` is, over the completion, the
`c`-rescaling of the logarithm of `Φ`. -/
private lemma map_smul_of_isScaledLog (hl : IsScaledLog c Φ lhat) :
    MvPowerSeries.map (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K))
        (c • lhat) =
      rescale (fun _ ↦ algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) c)
        ((Φ.map (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K))).log ()) := by
  refine map_eq_rescale_iff.mpr fun d ↦ ?_
  rw [MvPowerSeries.coeff_smul, map_mul, ValuationSubring.algebraMap_apply,
    ValuationSubring.algebraMap_apply, hl d, ← mul_assoc, ← pow_succ']
  rcases Nat.eq_zero_or_pos d.degree with h0 | hpos
  · obtain rfl : d = 0 := (Finsupp.degree_eq_zero_iff d).mp h0
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_log, mul_zero, mul_zero]
  · rw [Nat.sub_add_cancel hpos]

open FormalGroupLaw in
/-- The additivity of the divided scaled logarithm for the `c`-scaled formal group law,
obtained from `ChabautyColeman.FormalGroupLaw.subst_scaledF_of_map_eq_rescale` for `c • lhat` by
cancelling `c`. -/
private lemma subst_scaledF_of_isScaledLog [CharZero K] (hc0 : c ≠ 0)
    (hl : IsScaledLog c Φ lhat) :
    MvPowerSeries.subst (Φ.scaledF c) lhat =
      MvPowerSeries.subst (fun s : Unit ↦ (X (Sum.inl s) :
          MvPowerSeries (Unit ⊕ Unit) (v.adicCompletionIntegers K))) lhat +
        MvPowerSeries.subst (fun s : Unit ↦ (X (Sum.inr s) :
            MvPowerSeries (Unit ⊕ Unit) (v.adicCompletionIntegers K))) lhat := by
  have h := Φ.subst_scaledF_of_map_eq_rescale coe_injective
    (fun _ ↦ map_smul_of_isScaledLog hl) ()
  rw [subst_smul (Φ.hasSubst_scaledF _),
    subst_smul (hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_X _),
    subst_smul (hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_X _), ← smul_add] at h
  exact smul_right_injective _ hc0 h

variable (Φ) in
open FormalGroupLaw in
/-- For a nonzero multiple `c` of the residue characteristic `p` of `𝒪_v`, the logarithm `λ` of
`Φ`, scaled to `lhat = λ(c X) / c`, has integral coefficients and an integral compositional
inverse `ehat`, and `lhat` is additive for the `c`-scaled formal group law. For a uniformizer
`π`, the power `c = π ^ e` is such a multiple when `e` is at least the absolute ramification index
(`IsDedekindDomain.HeightOneSpectrum.dvd_irreducible_pow_iff`). -/
theorem exists_scaledLog [CharZero K] {p : ℕ} (hp : p.Prime)
    (hpmem : (p : v.adicCompletionIntegers K) ∈ maximalIdeal (v.adicCompletionIntegers K))
    (hc0 : c ≠ 0) (hpc : (p : v.adicCompletionIntegers K) ∣ c) :
    ∃ lhat ehat : MvPowerSeries Unit (v.adicCompletionIntegers K),
      constantCoeff lhat = 0 ∧ constantCoeff ehat = 0 ∧
      MvPowerSeries.subst (fun _ : Unit ↦ ehat) lhat = X () ∧
      MvPowerSeries.subst (fun _ : Unit ↦ lhat) ehat = X () ∧
      MvPowerSeries.subst (Φ.scaledF c) lhat =
        MvPowerSeries.subst (fun s : Unit ↦ (X (Sum.inl s) :
            MvPowerSeries (Unit ⊕ Unit) (v.adicCompletionIntegers K))) lhat +
          MvPowerSeries.subst (fun s : Unit ↦ (X (Sum.inr s) :
              MvPowerSeries (Unit ⊕ Unit) (v.adicCompletionIntegers K))) lhat := by
  obtain ⟨lhat, hl⟩ := exists_integral_scaled_log hp hpmem hpc Φ
  have ha := sub_X_of_isScaledLog hl
  exact ⟨lhat, invSubst (fun _ ↦ lhat) (), constantCoeff_of_isScaledLog hl,
    constantCoeff_invSubst ha (), subst_invSubst ha (), subst_a_invSubst ha (),
    subst_scaledF_of_isScaledLog hc0 hl⟩

end ScaledPackage

end AdicScaledLog

/-! ### The evaluated scaled logarithm on the maximal ideal -/

section EvalLayer

open MvPSeries

variable {O : Type*} [CommRing O] [IsLocalRing O] [UniformSpace O]
  [Fact (IsAdic (maximalIdeal O))]

private lemma hasEval_pair {s₁ s₂ : O} (h₁ : s₁ ∈ maximalIdeal O) (h₂ : s₂ ∈ maximalIdeal O) :
    MvPowerSeries.HasEval (Sum.elim (fun _ : Unit ↦ s₁) fun _ : Unit ↦ s₂) :=
  hasEval_of_mem fun i ↦ by rcases i with u | u <;> simpa

variable [IsUniformAddGroup O] [CompleteSpace O] [T2Space O] [IsTopologicalRing O]

/-- Evaluation of a one-variable series without constant term maps `𝔪` to `𝔪`. -/
theorem eval_unit_mem {t : O} (ht : t ∈ maximalIdeal O) {h : MvPowerSeries Unit O}
    (hcc : constantCoeff h = 0) : eval (fun _ : Unit ↦ t) h ∈ maximalIdeal O :=
  eval_mem_maximalIdeal (hasEval_of_mem fun _ ↦ ht) (fun _ ↦ ht) h (hcc ▸ zero_mem _)

/-- Evaluation of a one-variable series without constant term maps `𝔪 ^ k` to `𝔪 ^ k`. -/
theorem eval_unit_mem_pow {t : O} (ht : t ∈ maximalIdeal O) {k : ℕ}
    (hk : t ∈ maximalIdeal O ^ k) {h : MvPowerSeries Unit O} (hcc : constantCoeff h = 0) :
    eval (fun _ : Unit ↦ t) h ∈ maximalIdeal O ^ k :=
  eval_mem_maximalIdeal_pow (hasEval_of_mem fun _ ↦ ht) (fun _ ↦ hk) h (hcc ▸ zero_mem _)

/-- Evaluating a composition identity `h ∘ g = X`: the evaluations of `g` and `h` are
mutually inverse on `𝔪`. -/
theorem eval_eval_of_subst_eq_X {t : O} (ht : t ∈ maximalIdeal O)
    {g h : MvPowerSeries Unit O} (hg0 : constantCoeff g = 0)
    (hcomp : MvPowerSeries.subst (fun _ : Unit ↦ g) h = X ()) :
    eval (fun _ : Unit ↦ eval (fun _ : Unit ↦ t) g) h = t := by
  have hE : MvPowerSeries.HasEval (fun _ : Unit ↦ t) := hasEval_of_mem fun _ ↦ ht
  have hS : MvPowerSeries.HasSubst (fun _ : Unit ↦ g) :=
    hasSubst_of_constantCoeff_zero fun _ ↦ hg0
  have h1 := congrArg (eval (fun _ : Unit ↦ t)) hcomp
  rwa [eval_subst hE hS, eval_X] at h1

/-- If `g` is a one-variable series without constant term and `h ∘ g = X`, then the value of `g`
at a point `t` of `𝔪` lies in `𝔪 ^ k` exactly when `t` does. -/
theorem eval_unit_mem_pow_iff_of_subst_eq_X {t : O} (ht : t ∈ maximalIdeal O)
    {g h : MvPowerSeries Unit O} (hg0 : constantCoeff g = 0)
    (hcomp : MvPowerSeries.subst (fun _ : Unit ↦ g) h = X ()) {k : ℕ} :
    eval (fun _ : Unit ↦ t) g ∈ maximalIdeal O ^ k ↔ t ∈ maximalIdeal O ^ k := by
  have hh0 : constantCoeff h = 0 := by
    rw [← constantCoeff_subst_of_constantCoeff_zero (hasSubst_of_constantCoeff_zero fun _ ↦ hg0)
      fun _ ↦ hg0, hcomp, constantCoeff_X]
  exact ⟨fun hk ↦ eval_eval_of_subst_eq_X ht hg0 hcomp ▸
    eval_unit_mem_pow (eval_unit_mem ht hg0) hk hh0, fun hk ↦ eval_unit_mem_pow ht hk hg0⟩

open FormalGroupLaw in
/-- Additivity of the evaluated scaled logarithm: evaluating the descended identity at a
pair of points of `𝔪`. -/
theorem eval_scaledF_add (Φ : FormalGroupLaw O Unit) {c : O}
    {lhat : MvPowerSeries Unit O}
    (hadd : MvPowerSeries.subst (Φ.scaledF c) lhat =
      MvPowerSeries.subst (fun s : Unit ↦ (X (Sum.inl s) :
          MvPowerSeries (Unit ⊕ Unit) O)) lhat +
        MvPowerSeries.subst (fun s : Unit ↦ (X (Sum.inr s) :
            MvPowerSeries (Unit ⊕ Unit) O)) lhat)
    {s₁ s₂ : O} (h₁ : s₁ ∈ maximalIdeal O) (h₂ : s₂ ∈ maximalIdeal O) :
    eval (fun _ : Unit ↦ eval (Sum.elim (fun _ : Unit ↦ s₁) fun _ : Unit ↦ s₂)
        (Φ.scaledF c ())) lhat =
      eval (fun _ : Unit ↦ s₁) lhat + eval (fun _ : Unit ↦ s₂) lhat := by
  have hE := hasEval_pair h₁ h₂
  have hInl : MvPowerSeries.HasSubst fun s : Unit ↦ (X (Sum.inl s) :
      MvPowerSeries (Unit ⊕ Unit) O) := hasSubst_of_constantCoeff_zero fun s ↦ by simp
  have hInr : MvPowerSeries.HasSubst fun s : Unit ↦ (X (Sum.inr s) :
      MvPowerSeries (Unit ⊕ Unit) O) := hasSubst_of_constantCoeff_zero fun s ↦ by simp
  have h1 := congrArg (eval (Sum.elim (fun _ : Unit ↦ s₁) fun _ : Unit ↦ s₂)) hadd
  rw [eval_add hE, eval_subst hE (Φ.hasSubst_scaledF c), eval_subst hE hInl,
    eval_subst hE hInr,
    show (fun s : Unit ↦ eval (Sum.elim (fun _ : Unit ↦ s₁) fun _ : Unit ↦ s₂)
      (X (Sum.inl s) : MvPowerSeries (Unit ⊕ Unit) O)) = fun _ : Unit ↦ s₁ from
      funext fun s ↦ by rw [eval_X, Sum.elim_inl],
    show (fun s : Unit ↦ eval (Sum.elim (fun _ : Unit ↦ s₁) fun _ : Unit ↦ s₂)
      (X (Sum.inr s) : MvPowerSeries (Unit ⊕ Unit) O)) = fun _ : Unit ↦ s₂ from
      funext fun s ↦ by rw [eval_X, Sum.elim_inr]] at h1
  exact h1

open FormalGroupLaw in
/-- Compatibility of the scaled formal group sum with the original one: evaluating `F` at
`(c·s₁, c·s₂)` is `c` times the evaluated scaled sum. -/
theorem eval_F_eq_mul_eval_scaledF (Φ : FormalGroupLaw O Unit) (c : O)
    {s₁ s₂ : O} (h₁ : s₁ ∈ maximalIdeal O) (h₂ : s₂ ∈ maximalIdeal O) :
    eval (Sum.elim (fun _ : Unit ↦ c * s₁) fun _ : Unit ↦ c * s₂) (Φ.F ()) =
      c * eval (Sum.elim (fun _ : Unit ↦ s₁) fun _ : Unit ↦ s₂) (Φ.scaledF c ()) := by
  have := MvPSeries.eval_rescale (hasEval_pair h₁ h₂) (fun _ ↦ c) (Φ.F ())
  rw [← Φ.smul_scaledF, smul_eq_C_mul, eval_mul (hasEval_pair h₁ h₂), eval_C] at this
  rw [this]
  congr 1
  ext (u | u) <;> rfl

end EvalLayer

/-! ### Divisibility of the multiplication-by-`p` coefficients over `𝒪_v` -/

section AdicMulSeries

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum FormalGroupLaw

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] {v : HeightOneSpectrum R}
  (Φ : FormalGroupLaw (v.adicCompletionIntegers K) Unit)

private lemma constantCoeff_diffInv : constantCoeff (Φ.diffMatrix⁻¹ () ()) = 1 := by
  simpa using Φ.constantCoeff_diffMatrixInv_apply () ()

variable [CharZero K]

/-- The derivative identity `(M⁻¹ ∘ ψ_m) · ψ_m′ = m • M⁻¹`, descended to `𝒪_v`. -/
private lemma subst_mulSeries_diffInv_mul_pderiv_int (m : ℕ) :
    MvPowerSeries.subst (fun _ : Unit ↦ Φ.mulSeries m) (Φ.diffMatrix⁻¹ () ()) *
        pderiv () (Φ.mulSeries m) =
      m • Φ.diffMatrix⁻¹ () () := by
  apply MvPowerSeries.map_injective _ coe_injective
  have h := (Φ.map (algebraMap _ (v.adicCompletion K))).subst_mulSeries_diffInv_mul_pderiv m
  rw [Φ.diffMatrixInv_map, Matrix.map_apply, ← Φ.map_mulSeries] at h
  rwa [map_mul, map_subst (Φ.hasSubst_mulSeries m), map_pderiv, map_nsmul]

/-- The coefficients of the derivative of `ψ_m` are divisible by `m`. -/
private lemma coeff_pderiv_mulSeries_mem (m : ℕ) (e : Unit →₀ ℕ) :
    coeff e (pderiv () (Φ.mulSeries m)) ∈ Ideal.span {(m : v.adicCompletionIntegers K)} := by
  have hU : IsUnit (MvPowerSeries.subst (fun _ : Unit ↦ Φ.mulSeries m)
      (Φ.diffMatrix⁻¹ () ())) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff,
      constantCoeff_subst_of_constantCoeff_zero (Φ.hasSubst_mulSeries m)
        (fun _ ↦ Φ.constantCoeff_mulSeries m), constantCoeff_diffInv Φ]
    exact isUnit_one
  obtain ⟨Uinv, hUinv⟩ := hU.exists_left_inv
  have hψ : pderiv () (Φ.mulSeries m) = Uinv * (m • Φ.diffMatrix⁻¹ () ()) := by
    rw [← subst_mulSeries_diffInv_mul_pderiv_int Φ m, ← mul_assoc, hUinv, one_mul]
  rw [hψ, MvPowerSeries.coeff_mul]
  refine Ideal.sum_mem _ fun x hx ↦ ?_
  rw [map_nsmul, nsmul_eq_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _
    (Ideal.mem_span_singleton_self _))

/-- The linear coefficient of the multiplication-by-`m` series is `m`. -/
theorem coeff_single_mulSeries (m : ℕ) :
    coeff (Finsupp.single () 1) (Φ.mulSeries m) = m := by
  have h := congrArg constantCoeff (subst_mulSeries_diffInv_mul_pderiv_int Φ m)
  rw [map_mul, constantCoeff_subst_of_constantCoeff_zero (Φ.hasSubst_mulSeries m)
      (fun _ ↦ Φ.constantCoeff_mulSeries m), constantCoeff_diffInv Φ, one_mul, map_nsmul,
    constantCoeff_diffInv, ← coeff_zero_eq_constantCoeff_apply, coeff_pderiv] at h
  simpa using h

/-- The coefficients of `ψ_p` in degrees not divisible by `p` are divisible by `p`. -/
theorem coeff_mulSeries_mem_span {p : ℕ} (hp : p.Prime)
    (hpmem : (p : v.adicCompletionIntegers K) ∈ maximalIdeal (v.adicCompletionIntegers K))
    {d : Unit →₀ ℕ} (hd : ¬ p ∣ d ()) :
    coeff d (Φ.mulSeries p) ∈ Ideal.span {(p : v.adicCompletionIntegers K)} := by
  have hne : d () ≠ 0 := fun h ↦ hd (h ▸ dvd_zero p)
  have hstep := coeff_pderiv_mulSeries_mem Φ p (d - Finsupp.single () 1)
  rw [coeff_pderiv] at hstep
  have hd1 : (d - Finsupp.single () 1) + Finsupp.single () 1 = d :=
    Finsupp.ext fun i ↦ by
      cases i
      simp [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hne)]
  have hd2 : ((d - Finsupp.single () 1 : Unit →₀ ℕ) () : v.adicCompletionIntegers K) + 1 =
      (d () : v.adicCompletionIntegers K) := by
    rw [Finsupp.tsub_apply, Finsupp.single_eq_same,
      Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hne), Nat.cast_one, sub_add_cancel]
  rw [hd1, hd2] at hstep
  obtain ⟨u, hu⟩ := (isUnit_natCast_of_not_dvd hp hpmem hd).exists_left_inv
  rw [show coeff d (Φ.mulSeries p) =
      coeff d (Φ.mulSeries p) * (d () : v.adicCompletionIntegers K) * u by
    rw [mul_assoc, mul_comm _ u, hu, mul_one]]
  exact Ideal.mul_mem_right _ _ hstep

end AdicMulSeries

end ChabautyColeman

end

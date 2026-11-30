/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
-- Vendored from the Chabauty project (`Chabauty/Series/MvPSeries.lean`).

module

public import EllipticCurves.Mathlib.Chabauty.AdicTopology
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology

import EllipticCurves.Mathlib.Chabauty.MvPowerSeriesPDeriv

/-!
# The p-adic kit: multivariate evaluation

Evaluation of a multivariate power series `h ∈ O⟦z_s : s ∈ σ⟧` at a family of points of
the maximal ideal (`ChabautyColeman.MvPSeries.eval`), as a thin layer over Mathlib's
`MvPowerSeries.eval₂`, in the standing setting of the `p`-adic kit: `O` is a complete
Hausdorff uniform ring that is local, with the adic topology of its maximal ideal
(`[Fact (IsAdic (maximalIdeal O))]`; the model case is `ℤ_p`).
For a finite index type, any family in the maximal ideal is a legitimate evaluation
point (`ChabautyColeman.MvPSeries.hasEval_of_mem`); evaluation is a ring homomorphism
(`ChabautyColeman.MvPSeries.evalRingHom`) computed by a convergent sum
(`ChabautyColeman.MvPSeries.hasSum_eval`).

Composition: Mathlib's formal substitution `MvPowerSeries.subst` is continuous for the
product topologies (`MvPowerSeries.continuous_subst'` — each coefficient of
`subst a f` is a fixed finite linear combination of coefficients of `f`, by
`MvPowerSeries.coeff_subst_finite` applied to the all-ones series), whence evaluation of
a substitution is evaluation at the evaluated family
(`ChabautyColeman.MvPSeries.eval_subst`, via uniqueness of continuous algebra
homomorphisms `MvPowerSeries.aeval_unique`), and the evaluated family is itself a
legitimate evaluation point (`ChabautyColeman.MvPSeries.hasEval_eval`).

The chain rule mentioned in the blueprint node is `MvPowerSeries.pderiv_subst` in
`EllipticCurves.Mathlib.Chabauty.MvPowerSeriesPDeriv`: Mathlib provides the formal partial
derivative `MvPowerSeries.pderiv`, but no chain rule for `subst`.

Blueprint node: `def:mv-eval`.
-/

@[expose] public section


open MvPowerSeries IsLocalRing Filter
open scoped MvPowerSeries.WithPiTopology

/-- A monomial evaluated at a point whose coordinates lie in `I` lies in `I ^ d.degree`. -/
theorem Ideal.finsuppProd_pow_mem_pow_degree {σ R : Type*} [CommSemiring R] {I : Ideal R}
    {z : σ → R} (hz : ∀ i, z i ∈ I) (d : σ →₀ ℕ) :
    (d.prod fun s e ↦ z s ^ e) ∈ I ^ d.degree := by
  rw [Finsupp.prod, Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod fun s _ ↦ Ideal.pow_mem_pow (hz s) _

/-- A nonconstant monomial evaluated at a point whose coordinates lie in an ideal `I` lies
in `I`. -/
theorem Ideal.finsuppProd_pow_mem {σ R : Type*} [CommSemiring R] {I : Ideal R} {z : σ → R}
    (hz : ∀ i, z i ∈ I) {d : σ →₀ ℕ} (hd : d ≠ 0) :
    (d.prod fun s e ↦ z s ^ e) ∈ I :=
  Ideal.pow_le_self (by simpa [Finsupp.degree_eq_zero_iff] using hd)
    (Ideal.finsuppProd_pow_mem_pow_degree hz d)

namespace ChabautyColeman

namespace MvPSeries

variable {σ : Type*} {O : Type*} [CommRing O] [UniformSpace O]

/-- Evaluation of a multivariate power series at a family of points of the maximal
ideal: the convergent sum `∑ a_d z₀^d` (junk if the series does not converge). -/
noncomputable def eval (z₀ : σ → O) (h : MvPowerSeries σ O) : O :=
  MvPowerSeries.eval₂ (RingHom.id O) z₀ h

@[simp]
theorem eval_coe (f : MvPolynomial σ O) (z₀ : σ → O) :
    eval z₀ (f : MvPowerSeries σ O) = MvPolynomial.eval z₀ f := by
  rw [eval, eval₂_coe, MvPolynomial.eval₂_id]

@[simp]
theorem eval_C (r : O) (z₀ : σ → O) : eval z₀ (C r) = r :=
  eval₂_C _ _ r

@[simp]
theorem eval_X (z₀ : σ → O) (s : σ) : eval z₀ (X s) = z₀ s :=
  eval₂_X _ _ s

@[simp]
theorem eval_zero (z₀ : σ → O) : eval z₀ (0 : MvPowerSeries σ O) = 0 := by
  rw [show (0 : MvPowerSeries σ O) = C 0 from (map_zero _).symm, eval_C]

section substContinuity

variable [IsTopologicalRing O]

private lemma continuous_substAlgHom {τ : Type*} {a : τ → MvPowerSeries σ O}
    (ha : MvPowerSeries.HasSubst a) :
    Continuous (MvPowerSeries.substAlgHom (R := O) (S := O) ha) := by
  rw [MvPowerSeries.coe_substAlgHom]
  exact MvPowerSeries.continuous_subst' ha

end substContinuity

variable [IsLocalRing O] [Fact (IsAdic (maximalIdeal O))]

/-- Families of points of the maximal ideal, indexed by a finite type, are legitimate
evaluation points for multivariate power series. -/
theorem hasEval_of_mem [Finite σ] {z₀ : σ → O} (hz₀ : ∀ i, z₀ i ∈ maximalIdeal O) :
    MvPowerSeries.HasEval z₀ where
  hpow i := (Fact.out : IsAdic (maximalIdeal O)).isTopologicallyNilpotent_of_mem (hz₀ i)
  tendsto_zero := by
    rw [Filter.cofinite_eq_bot]
    exact tendsto_bot

variable [IsUniformAddGroup O] [CompleteSpace O] [T2Space O] [IsTopologicalRing O]
variable {τ : Type*} {z₀ : σ → O} (hz₀ : MvPowerSeries.HasEval z₀)

include hz₀ in
/-- The defining series of `ChabautyColeman.MvPSeries.eval` converges. -/
theorem hasSum_eval (h : MvPowerSeries σ O) :
    HasSum (fun d : σ →₀ ℕ ↦ coeff d h * d.prod fun s e ↦ z₀ s ^ e) (eval z₀ h) :=
  hasSum_eval₂ continuous_id hz₀ h

include hz₀ in
theorem eval_eq_tsum (h : MvPowerSeries σ O) :
    eval z₀ h = ∑' d : σ →₀ ℕ, coeff d h * d.prod fun s e ↦ z₀ s ^ e :=
  (hasSum_eval hz₀ h).tsum_eq.symm

/-- Evaluation at a legitimate point, as a ring homomorphism. -/
noncomputable def evalRingHom (hz₀ : MvPowerSeries.HasEval z₀) : MvPowerSeries σ O →+* O :=
  MvPowerSeries.eval₂Hom (φ := RingHom.id O) continuous_id hz₀

theorem coe_evalRingHom : ⇑(evalRingHom hz₀) = eval z₀ :=
  coe_eval₂Hom (φ := RingHom.id O) continuous_id hz₀

@[simp]
theorem evalRingHom_apply (h : MvPowerSeries σ O) : evalRingHom hz₀ h = eval z₀ h :=
  congrFun (coe_evalRingHom hz₀) h

theorem continuous_evalRingHom : Continuous (evalRingHom hz₀) := by
  rw [coe_evalRingHom]
  exact continuous_eval₂ (φ := RingHom.id O) continuous_id hz₀

include hz₀

theorem eval_add (h₁ h₂ : MvPowerSeries σ O) :
    eval z₀ (h₁ + h₂) = eval z₀ h₁ + eval z₀ h₂ := by
  simpa using map_add (evalRingHom hz₀) h₁ h₂

theorem eval_mul (h₁ h₂ : MvPowerSeries σ O) :
    eval z₀ (h₁ * h₂) = eval z₀ h₁ * eval z₀ h₂ := by
  simpa using map_mul (evalRingHom hz₀) h₁ h₂

theorem eval_pow (h : MvPowerSeries σ O) (n : ℕ) : eval z₀ (h ^ n) = eval z₀ h ^ n := by
  simpa using map_pow (evalRingHom hz₀) h n

theorem eval_sub (h₁ h₂ : MvPowerSeries σ O) :
    eval z₀ (h₁ - h₂) = eval z₀ h₁ - eval z₀ h₂ := by
  simpa using map_sub (evalRingHom hz₀) h₁ h₂

/-- The value of a multivariate power series at a point of the maximal ideal is
congruent to its constant coefficient modulo the maximal ideal. -/
theorem eval_sub_constantCoeff_mem (hmem : ∀ i, z₀ i ∈ maximalIdeal O)
    (h : MvPowerSeries σ O) :
    eval z₀ h - constantCoeff h ∈ maximalIdeal O := by
  classical
  have hval (d : σ →₀ ℕ) : Function.update
      (fun d ↦ coeff d h * d.prod fun s e ↦ z₀ s ^ e) 0 0 d ∈ maximalIdeal O := by
    rcases eq_or_ne d 0 with rfl | hd
    · simp
    · rw [Function.update_of_ne hd]
      exact Ideal.mul_mem_left _ _ (Ideal.finsuppProd_pow_mem hmem hd)
  have := ((hasSum_eval hz₀ h).update 0 0).tsum_eq ▸ tsum_mem isClosed_maximalIdeal hval
  simpa [neg_add_eq_sub] using this

/-- Values of a power series with constant coefficient in the maximal ideal lie in the
maximal ideal. -/
theorem eval_mem_maximalIdeal (hmem : ∀ i, z₀ i ∈ maximalIdeal O)
    (h : MvPowerSeries σ O) (hcc : constantCoeff h ∈ maximalIdeal O) :
    eval z₀ h ∈ maximalIdeal O := by
  have := Ideal.add_mem _ (eval_sub_constantCoeff_mem hz₀ hmem h) hcc
  simpa using this

/-- The value at points of `𝔪^k` of a series whose constant coefficient lies in `𝔪^k`
lies in `𝔪^k`. -/
theorem eval_mem_maximalIdeal_pow {k : ℕ} (hmem : ∀ i, z₀ i ∈ maximalIdeal O ^ k)
    (h : MvPowerSeries σ O) (hcc : constantCoeff h ∈ maximalIdeal O ^ k) :
    eval z₀ h ∈ maximalIdeal O ^ k := by
  rw [← (hasSum_eval hz₀ h).tsum_eq]
  refine tsum_mem (IsAdic.isClosed_pow Fact.out k) fun d ↦ ?_
  rcases eq_or_ne d 0 with rfl | hd
  · simpa using hcc
  · exact Ideal.mul_mem_left _ _ (Ideal.finsuppProd_pow_mem hmem hd)

/-- The value at points of `𝔪^j` of a series whose coefficients lie in `𝔪^a` and vanish
below total degree `c` lies in `𝔪^(a + c·j)`. -/
theorem eval_mem_maximalIdeal_pow_add_mul {j a c : ℕ} (hmem : ∀ i, z₀ i ∈ maximalIdeal O ^ j)
    (h : MvPowerSeries σ O) (hcoeff : ∀ d : σ →₀ ℕ, coeff d h ∈ maximalIdeal O ^ a)
    (hlow : ∀ d : σ →₀ ℕ, d.degree < c → coeff d h = 0) :
    eval z₀ h ∈ maximalIdeal O ^ (a + c * j) := by
  refine (hasSum_eval hz₀ h).tsum_eq ▸ tsum_mem (IsAdic.isClosed_pow Fact.out _) fun d ↦ ?_
  rcases lt_or_ge d.degree c with hlt | hge
  · simp [hlow d hlt]
  rw [pow_add]
  refine Ideal.mul_mem_mul (hcoeff d) (Ideal.pow_le_pow_right (Nat.mul_le_mul_right j hge) ?_)
  simpa [← pow_mul'] using Ideal.finsuppProd_pow_mem_pow_degree hmem d

/-- The value at points of `𝔪^j` of a series whose coefficients vanish below total degree
`c` lies in `𝔪^(c·j)`. -/
theorem eval_mem_maximalIdeal_pow_mul {j c : ℕ} (hmem : ∀ i, z₀ i ∈ maximalIdeal O ^ j)
    (h : MvPowerSeries σ O) (hcoeff : ∀ d : σ →₀ ℕ, d.degree < c → coeff d h = 0) :
    eval z₀ h ∈ maximalIdeal O ^ (c * j) := by
  simpa using eval_mem_maximalIdeal_pow_add_mul hz₀ (a := 0) hmem h (by simp) hcoeff

section algHomCompat

variable {ψ : MvPowerSeries τ O →ₐ[O] MvPowerSeries σ O} (hψ : Continuous ψ)

include hψ

/-- The values of a continuous algebra homomorphism of power series rings at the
variables form a legitimate evaluation point. -/
theorem hasEval_eval_algHom :
    MvPowerSeries.HasEval fun s ↦ eval z₀ (ψ (MvPowerSeries.X s)) := by
  have hcont : Continuous ((MvPowerSeries.aeval hz₀).comp ψ) := by
    rw [AlgHom.coe_comp]
    exact (MvPowerSeries.continuous_aeval hz₀).comp hψ
  have hXs : (fun s ↦ ((MvPowerSeries.aeval hz₀).comp ψ) (MvPowerSeries.X s)) =
      fun s ↦ eval z₀ (ψ (MvPowerSeries.X s)) := by
    funext s
    rw [AlgHom.comp_apply]
    exact congrFun (MvPowerSeries.coe_aeval hz₀) _
  exact hXs ▸ MvPowerSeries.HasEval.X.map hcont

/-- Evaluation along a continuous algebra homomorphism of power series rings is
evaluation at the images of the variables (by uniqueness of continuous algebra
homomorphisms). -/
theorem eval_algHom (h : MvPowerSeries τ O) :
    eval z₀ (ψ h) = eval (fun s ↦ eval z₀ (ψ (MvPowerSeries.X s))) h := by
  have hcont : Continuous ((MvPowerSeries.aeval hz₀).comp ψ) := by
    rw [AlgHom.coe_comp]
    exact (MvPowerSeries.continuous_aeval hz₀).comp hψ
  have happ := congrFun (congrArg DFunLike.coe (MvPowerSeries.aeval_unique hcont)) h
  have hXs : (fun s ↦ ((MvPowerSeries.aeval hz₀).comp ψ) (MvPowerSeries.X s)) =
      fun s ↦ eval z₀ (ψ (MvPowerSeries.X s)) := by
    funext s
    rw [AlgHom.comp_apply]
    exact congrFun (MvPowerSeries.coe_aeval hz₀) _
  have h1 : ((MvPowerSeries.aeval hz₀).comp ψ) h = eval z₀ (ψ h) := by
    rw [AlgHom.comp_apply]
    exact congrFun (MvPowerSeries.coe_aeval hz₀) _
  have h2 : (MvPowerSeries.aeval (MvPowerSeries.HasEval.X.map hcont)) h =
      eval (fun s ↦ eval z₀ (ψ (MvPowerSeries.X s))) h := by
    rw [← hXs]
    exact congrFun (MvPowerSeries.coe_aeval _) h
  rw [← h1, ← happ, h2]

end algHomCompat

section subst

variable {a : τ → MvPowerSeries σ O} (ha : MvPowerSeries.HasSubst a)

include ha

/-- The family of values of a substitutable family is a legitimate evaluation point. -/
theorem hasEval_eval : MvPowerSeries.HasEval fun s ↦ eval z₀ (a s) := by
  have := hasEval_eval_algHom hz₀ (continuous_substAlgHom ha)
  simpa [MvPowerSeries.substAlgHom_apply, MvPowerSeries.subst_X ha] using this

/-- Evaluation of a (formal) substitution is evaluation at the evaluated family. -/
theorem eval_subst (h : MvPowerSeries τ O) :
    eval z₀ (MvPowerSeries.subst a h) = eval (fun s ↦ eval z₀ (a s)) h := by
  have := eval_algHom hz₀ (continuous_substAlgHom ha) h
  simpa [MvPowerSeries.substAlgHom_apply, MvPowerSeries.subst_X ha] using this

end subst

theorem eval_rescale (a : σ → O) (f : MvPowerSeries σ O) :
    eval z₀ (rescale a f) = eval (a * z₀) f := by
  rw [rescale_eq_subst, eval_subst hz₀ (HasSubst.smul_X a)]
  congr 1
  ext s
  simp [smul_eq_C_mul, eval_mul hz₀]

end MvPSeries

end ChabautyColeman

end

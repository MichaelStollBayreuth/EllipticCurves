/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
-- Vendored from the Chabauty project (`Chabauty/Series/MvPSeries.lean`).

module

public import Mathlib.RingTheory.MvPowerSeries.Evaluation
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import EllipticCurves.Mathlib.Chabauty.MvPowerSeriesPDeriv
public import EllipticCurves.Mathlib.Chabauty.AdicTopology

public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

import EllipticCurves.Mathlib.Finsupp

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

For power series whose coefficients *decay* (tend to `0` cofinitely), evaluation
converges at *any* family of points of `O` — not only those in the maximal ideal —
because the terms tend to `0` for a bounded point family; this is
`ChabautyColeman.MvPSeries.evalT`, agreeing with `eval` where the latter converges
(`ChabautyColeman.MvPSeries.evalT_eq_eval`).

Blueprint nodes: `def:mv-eval`, `def:mv-evalT`.
-/

@[expose] public section


open MvPowerSeries IsLocalRing Filter Topology
open scoped MvPowerSeries.WithPiTopology

/-- On `ι →₀ ℕ` with `ι` finite, the total degree tends to `∞` along the cofinite
filter: only finitely many multi-indices have degree below any bound. -/
theorem Finsupp.tendsto_degree_cofinite {ι : Type*} [Finite ι] :
    Filter.Tendsto (Finsupp.degree : (ι →₀ ℕ) → ℕ) Filter.cofinite Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro b
  rw [Filter.eventually_cofinite]
  exact (Finsupp.finite_of_degree_le b).subset fun d hd ↦ le_of_lt (by simpa using hd)

/-- Unlike `tendsto_mul_cofinite_nhds_zero`, the second factor may depend on the first index,
and no continuity of the multiplication is needed. Both linearity conditions are used: for an
open two-sided ideal `I`, the product lies in `I` because `f a ∈ I` for all but finitely many
`a`, and for each remaining `a` because `g a b ∈ I` for all but finitely many `b`. -/
theorem IsLinearTopology.tendsto_mul_cofinite_nhds_zero {α β R : Type*} [Ring R]
    [TopologicalSpace R] [IsLinearTopology R R] [IsLinearTopology Rᵐᵒᵖ R] {f : α → R}
    {g : α → β → R} (hf : Tendsto f cofinite (𝓝 0)) (hg : ∀ a, Tendsto (g a) cofinite (𝓝 0)) :
    Tendsto (fun p : α × β ↦ f p.1 * g p.1 p.2) cofinite (𝓝 0) := by
  simp only [IsLinearTopology.hasBasis_twoSidedIdeal.tendsto_right_iff, eventually_cofinite,
    SetLike.mem_coe] at hf hg ⊢
  intro I hI
  refine ((hf I hI).biUnion fun a _ ↦ (hg a I hI).image (Prod.mk a)).subset ?_
  intro ⟨a, b⟩ h
  simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq, Prod.mk.injEq]
  exact ⟨a, fun ha ↦ h (I.mul_mem_right _ _ ha), b, fun hb ↦ h (I.mul_mem_left _ _ hb), rfl, rfl⟩

/-- The `HasSum` form of `MvPowerSeries.coeff_subst`: the sum has finite support, so it holds
for any topology on `S`. -/
theorem MvPowerSeries.hasSum_coeff_subst {σ τ R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [TopologicalSpace S] {a : σ → MvPowerSeries τ S} (ha : HasSubst a)
    (f : MvPowerSeries σ R) (e : τ →₀ ℕ) :
    HasSum (fun d ↦ coeff d f • coeff e (d.prod fun s n ↦ a s ^ n)) (coeff e (subst a f)) := by
  rw [coeff_subst ha f e, ← tsum_eq_finsum (L := .unconditional _) (coeff_subst_finite ha f e)]
  exact (summable_of_hasFiniteSupport (coeff_subst_finite ha f e)).hasSum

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

/-- Evaluation of a multivariate power series with decaying coefficients at an arbitrary
family of points of `O` (junk if the defining series does not converge). Unlike
`MvPSeries.eval`, the evaluation points need not lie in the maximal ideal; convergence is
supplied instead by the decay of the coefficients. -/
noncomputable def evalT (z : σ → O) (h : MvPowerSeries σ O) : O :=
  ∑' d : σ →₀ ℕ, coeff d h * d.prod fun s e ↦ z s ^ e

theorem evalT_eq_tsum (z : σ → O) (h : MvPowerSeries σ O) :
    evalT z h = ∑' d : σ →₀ ℕ, coeff d h * d.prod fun s e ↦ z s ^ e :=
  rfl

@[simp]
theorem evalT_zero (z : σ → O) : evalT z (0 : MvPowerSeries σ O) = 0 := by
  simp [evalT_eq_tsum]

@[simp]
theorem evalT_C (z : σ → O) (r : O) : evalT z (C r) = r := by
  classical
  rw [evalT_eq_tsum, tsum_eq_single 0]
  · simp
  · intro d hd
    rw [coeff_C, ite_eq_right hd, zero_mul]

@[simp]
theorem evalT_X (z : σ → O) (s : σ) : evalT z (X s : MvPowerSeries σ O) = z s := by
  classical
  rw [evalT_eq_tsum, tsum_eq_single (Finsupp.single s 1)]
  · simp [coeff_X, Finsupp.prod_single_index]
  · intro d hd
    rw [coeff_X, ite_eq_right hd, zero_mul]

@[simp]
theorem evalT_one (z : σ → O) : evalT z (1 : MvPowerSeries σ O) = 1 := by
  rw [show (1 : MvPowerSeries σ O) = C 1 from (map_one _).symm, evalT_C]

/-- The constant power series `1` has decaying coefficients. -/
theorem decay_one : Tendsto (fun d ↦ coeff d (1 : MvPowerSeries σ O)) cofinite (𝓝 0) := by
  classical
  refine tendsto_nhds_of_eventually_eq ?_
  rw [eventually_cofinite]
  refine Set.Finite.subset (Set.finite_singleton 0) fun d hd ↦ ?_
  simp only [Set.mem_ofPred_eq] at hd
  simp only [Set.mem_singleton_iff]
  by_contra hne
  exact hd (by rw [coeff_one, ite_eq_right hne])

/-- Coefficient decay is preserved by renaming the variables along an injection. -/
theorem decay_rename {τ : Type*} {e : σ → τ} (he : Function.Injective e) [TendstoCofinite e]
    {h : MvPowerSeries σ O} (hh : Tendsto (fun d ↦ coeff d h) cofinite (𝓝 0)) :
    Tendsto (fun x ↦ coeff x (rename e h)) cofinite (𝓝 0) := by
  refine tendsto_def.mpr fun U hU ↦ mem_cofinite.mpr ?_
  have h1 : {d : σ →₀ ℕ | coeff d h ∉ U}.Finite := by
    have h2 := tendsto_def.mp hh U hU
    rw [mem_cofinite] at h2
    exact h2.subset fun d hd ↦ hd
  refine ((h1.image (Finsupp.mapDomain e)).subset fun x hx ↦ ?_)
  rw [Set.mem_compl_iff, Set.mem_preimage] at hx
  by_cases hxr : x ∈ Set.range (Finsupp.mapDomain e)
  · obtain ⟨d, rfl⟩ := hxr
    refine ⟨d, ?_, rfl⟩
    rwa [Set.mem_ofPred_eq, ← coeff_embDomain_rename ⟨e, he⟩ h d,
      Finsupp.embDomain_eq_mapDomain]
  · rw [coeff_rename_eq_zero e h hxr] at hx
    exact absurd (mem_of_mem_nhds hU) hx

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

/-- A sufficient condition for the coefficients of a multivariate power series to decay
(hence for `evalT` to converge): each coefficient lies in a power of the maximal ideal
whose exponent tends to `∞` cofinitely. -/
theorem tendsto_coeff_zero_of_mem_pow {h : MvPowerSeries σ O} {e : (σ →₀ ℕ) → ℕ}
    (hmem : ∀ d, coeff d h ∈ maximalIdeal O ^ e d) (he : Tendsto e cofinite atTop) :
    Tendsto (fun d ↦ coeff d h) cofinite (𝓝 0) :=
  (Fact.out : IsAdic (maximalIdeal O)).tendsto_zero_of_mem_pow hmem he

variable [IsUniformAddGroup O] [CompleteSpace O]

/-- The defining series of `evalT` is summable when the coefficients of `h` decay. -/
theorem summable_evalT (z : σ → O) {h : MvPowerSeries σ O}
    (hh : Tendsto (fun d ↦ coeff d h) cofinite (𝓝 0)) :
    Summable fun d : σ →₀ ℕ ↦ coeff d h * d.prod fun s e ↦ z s ^ e :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (IsLinearTopology.tendsto_mul_zero_of_left _ _ hh)

theorem hasSum_evalT (z : σ → O) {h : MvPowerSeries σ O}
    (hh : Tendsto (fun d ↦ coeff d h) cofinite (𝓝 0)) :
    HasSum (fun d : σ →₀ ℕ ↦ coeff d h * d.prod fun s e ↦ z s ^ e) (evalT z h) :=
  (summable_evalT z hh).hasSum

variable [T2Space O] [IsTopologicalRing O]

/-- `evalT` is additive on power series with decaying coefficients. -/
theorem evalT_add (z : σ → O) {h₁ h₂ : MvPowerSeries σ O}
    (hh₁ : Tendsto (fun d ↦ coeff d h₁) cofinite (𝓝 0))
    (hh₂ : Tendsto (fun d ↦ coeff d h₂) cofinite (𝓝 0)) :
    evalT z (h₁ + h₂) = evalT z h₁ + evalT z h₂ := by
  have hsum := (hasSum_evalT z hh₁).add (hasSum_evalT z hh₂)
  simp only [← add_mul, ← map_add] at hsum
  exact hsum.tsum_eq

/-- The product of two coefficient-decaying power series again has decaying coefficients
(the coefficients are the Cauchy convolution of two null sequences). -/
theorem decay_mul {g₁ g₂ : MvPowerSeries σ O}
    (hh₁ : Tendsto (fun d ↦ coeff d g₁) cofinite (𝓝 0))
    (hh₂ : Tendsto (fun d ↦ coeff d g₂) cofinite (𝓝 0)) :
    Tendsto (fun d ↦ coeff d (g₁ * g₂)) cofinite (𝓝 0) := by
  classical
  have s₁ : Summable fun d ↦ coeff d g₁ :=
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero hh₁
  have s₂ : Summable fun d ↦ coeff d g₂ :=
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero hh₂
  have hs : Summable fun n ↦ coeff n (g₁ * g₂) :=
    (summable_sum_mul_antidiagonal_of_summable_mul (s₁.mul_of_nonarchimedean s₂)).congr
      fun n ↦ (coeff_mul n g₁ g₂).symm
  exact hs.tendsto_cofinite_zero

/-- `evalT` is multiplicative on power series with decaying coefficients: the Cauchy product
of the two convergent value series. -/
theorem evalT_mul (z : σ → O) {g₁ g₂ : MvPowerSeries σ O}
    (hh₁ : Tendsto (fun d ↦ coeff d g₁) cofinite (𝓝 0))
    (hh₂ : Tendsto (fun d ↦ coeff d g₂) cofinite (𝓝 0)) :
    evalT z (g₁ * g₂) = evalT z g₁ * evalT z g₂ := by
  classical
  have h₁ := summable_evalT z hh₁
  have h₂ := summable_evalT z hh₂
  simp_rw [evalT_eq_tsum,
    h₁.tsum_mul_tsum_eq_tsum_sum_antidiagonal h₂ (h₁.mul_of_nonarchimedean h₂),
    mul_comm (coeff _ _), ← coeff_rescale, ← coeff_mul, ← map_mul]

theorem decay_pow {g : MvPowerSeries σ O}
    (hh : Tendsto (fun d ↦ coeff d g) cofinite (𝓝 0)) (n : ℕ) :
    Tendsto (fun d ↦ coeff d (g ^ n)) cofinite (𝓝 0) := by
  induction n with
  | zero => simpa using decay_one
  | succ n ih => rw [pow_succ]; exact decay_mul ih hh

/-- A product `∏ᵢ (b i)^{mᵢ}` of coefficient-decaying series has decaying coefficients. -/
theorem decay_prod {ι : Type*} {b : ι → MvPowerSeries σ O}
    (hb : ∀ s, Tendsto (fun d ↦ coeff d (b s)) cofinite (𝓝 0)) (m : ι →₀ ℕ) :
    Tendsto (fun d ↦ coeff d (m.prod fun s e ↦ b s ^ e)) cofinite (𝓝 0) := by
  classical
  induction m using Finsupp.induction with
  | zero => simpa using decay_one
  | single_add s n m' hs hn ih =>
    rw [Finsupp.prod_single_add_pow]
    exact decay_mul (decay_pow (hb s) n) ih

theorem evalT_pow (z : σ → O) {g : MvPowerSeries σ O}
    (hh : Tendsto (fun d ↦ coeff d g) cofinite (𝓝 0)) (n : ℕ) :
    evalT z (g ^ n) = evalT z g ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, evalT_one]
  | succ n ih => rw [pow_succ, pow_succ, evalT_mul z (decay_pow hh n) hh, ih]

/-- `evalT` is multiplicative on products of powers of decaying series: it evaluates
`∏ᵢ (b i)^{mᵢ}` at the family of values `evalT z (b i)`. -/
theorem evalT_prod (z : σ → O) {ι : Type*} {b : ι → MvPowerSeries σ O}
    (hb : ∀ s, Tendsto (fun d ↦ coeff d (b s)) cofinite (𝓝 0)) (m : ι →₀ ℕ) :
    evalT z (m.prod fun s e ↦ b s ^ e) = m.prod fun s e ↦ evalT z (b s) ^ e := by
  classical
  induction m using Finsupp.induction with
  | zero => rw [Finsupp.prod_zero_index, Finsupp.prod_zero_index, evalT_one]
  | single_add s n m' hs hn ih =>
    rw [Finsupp.prod_single_add_pow, Finsupp.prod_single_add_pow,
      evalT_mul z (decay_pow (hb s) n) (decay_prod hb m'), evalT_pow z (hb s) n, ih]

variable {τ : Type*}

/-- Joint summability of the terms `coeff_m g · coeff_e(∏ aᵐ) · zᵉ` over `(m, e)`: the double
series behind `ChabautyColeman.MvPSeries.evalT_subst`. -/
private theorem summable_subst_terms (z : τ → O) {a : σ → MvPowerSeries τ O}
    {g : MvPowerSeries σ O} (hg : Tendsto (fun d ↦ coeff d g) cofinite (𝓝 0))
    (ha : ∀ s, Tendsto (fun d ↦ coeff d (a s)) cofinite (𝓝 0)) :
    Summable fun p : (σ →₀ ℕ) × (τ →₀ ℕ) ↦
      coeff p.1 g * (coeff p.2 (p.1.prod fun s e ↦ a s ^ e) * p.2.prod fun s e ↦ z s ^ e) :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <|
    IsLinearTopology.tendsto_mul_cofinite_nhds_zero hg fun m ↦
      IsLinearTopology.tendsto_mul_zero_of_left _ (fun e ↦ e.prod fun s e ↦ z s ^ e)
        (decay_prod ha m)

/-- **`evalT` composes with substitution**: evaluating a formal substitution at `z` is
evaluating the outer series at the family of values of the inner series. Both `g` and each
`a s` must have decaying coefficients. -/
theorem evalT_subst (z : τ → O) {a : σ → MvPowerSeries τ O} (ha_subst : MvPowerSeries.HasSubst a)
    {g : MvPowerSeries σ O} (hg : Tendsto (fun d ↦ coeff d g) cofinite (𝓝 0))
    (ha : ∀ s, Tendsto (fun d ↦ coeff d (a s)) cofinite (𝓝 0)) :
    evalT z (subst a g) = evalT (fun s ↦ evalT z (a s)) g := by
  have hsum := (summable_subst_terms z hg ha).hasSum
  have hbye := ((Equiv.prodComm _ _).hasSum_iff.mpr hsum).prod_fiberwise fun e ↦ by
    simpa [mul_assoc] using (hasSum_coeff_subst ha_subst g e).mul_right (e.prod fun s n ↦ z s ^ n)
  refine hbye.tsum_eq.trans ((hsum.prod_fiberwise fun m ↦
    (hasSum_evalT z (decay_prod ha m)).mul_left (coeff m g)).unique ?_)
  exact (hasSum_evalT _ hg).congr_fun fun m ↦ congr(coeff m g * $(evalT_prod z ha m))

variable {z₀ : σ → O} (hz₀ : MvPowerSeries.HasEval z₀)

include hz₀ in
/-- The defining series of `MvPSeries.eval` converges. -/
theorem hasSum_eval (h : MvPowerSeries σ O) :
    HasSum (fun d : σ →₀ ℕ ↦ coeff d h * d.prod fun s e ↦ z₀ s ^ e) (eval z₀ h) :=
  hasSum_eval₂ continuous_id hz₀ h

include hz₀ in
theorem eval_eq_tsum (h : MvPowerSeries σ O) :
    eval z₀ h = ∑' d : σ →₀ ℕ, coeff d h * d.prod fun s e ↦ z₀ s ^ e :=
  (hasSum_eval hz₀ h).tsum_eq.symm

include hz₀ in
/-- On a legitimate (point-nilpotent) evaluation point, `evalT` agrees with `eval`. -/
theorem evalT_eq_eval (h : MvPowerSeries σ O) : evalT z₀ h = eval z₀ h :=
  (hasSum_eval hz₀ h).tsum_eq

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
  have hXs : (fun s ↦ ((MvPowerSeries.aeval hz₀).comp ψ) (MvPowerSeries.X s))
      = fun s ↦ eval z₀ (ψ (MvPowerSeries.X s)) := by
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
  have hXs : (fun s ↦ ((MvPowerSeries.aeval hz₀).comp ψ) (MvPowerSeries.X s))
      = fun s ↦ eval z₀ (ψ (MvPowerSeries.X s)) := by
    funext s
    rw [AlgHom.comp_apply]
    exact congrFun (MvPowerSeries.coe_aeval hz₀) _
  have h1 : ((MvPowerSeries.aeval hz₀).comp ψ) h = eval z₀ (ψ h) := by
    rw [AlgHom.comp_apply]
    exact congrFun (MvPowerSeries.coe_aeval hz₀) _
  have h2 : (MvPowerSeries.aeval (MvPowerSeries.HasEval.X.map hcont)) h
      = eval (fun s ↦ eval z₀ (ψ (MvPowerSeries.X s))) h := by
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

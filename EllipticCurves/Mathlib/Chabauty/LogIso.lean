/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
-- Vendored from the Chabauty project (`Chabauty/Series/LogIso.lean`).

module

public import EllipticCurves.Mathlib.Chabauty.ExpConverge

/-!
# The logarithm isomorphism

The formal logarithm `Λ` of a formal group law is an injective homomorphism on `(pO)ⁿ`
when `p` is odd and `O` is unramified (`𝔪 = pO`). The `p`-scaled log `HL` (with
`f(coeff_d HL) = f(p)^{deg d}·coeff_d Λ`) has an injective evaluation map
`y ↦ (evalT y (HL i))ᵢ` (`ChabautyColeman.FormalGroupLaw.log_injective`), which turns the
`p`-scaled formal group sum `ChabautyColeman.FormalGroupLaw.scaledF` — `F(pX, pY)/p`,
integral with decaying coefficients, so convergent on all of `Oⁿ × Oⁿ` — into addition
(`ChabautyColeman.FormalGroupLaw.log_addHom`); `Λ(p·y) = f(evalT y (HL i))`.

Both halves descend a `K`-power-series identity to the `p`-scaled integral forms — via
`rescale`/`subst_comp_subst_apply`/`map_subst` and `f` injective — and then evaluate it
with `evalT_subst`: injectivity descends `Exp ∘ Λ = id` (`exp_comp_log`, through
`subst_descent`), additivity descends `Λ(F(X,Y)) = Λ(X) + Λ(Y)` (`log_subst_F`, through
`subst_scaledF_descent`). The scaled log is uniquely determined by its scaling relation
(`ChabautyColeman.FormalGroupLaw.scaled_log_unique`), so the two packages agree.

Blueprint node: `thm:log-iso`.
-/

@[expose] public section


open MvPowerSeries IsLocalRing Filter Topology ChabautyColeman.MvPSeries

namespace ChabautyColeman.FormalGroupLaw

section Helpers

variable {O : Type*} [CommRing O] {ι : Type*} {K : Type*} [CommRing K]
  {f : O →+* K} {p : ℕ}

theorem map_eq_rescale {H : MvPowerSeries ι O} {L : MvPowerSeries ι K}
    (hH : ∀ d, f (coeff d H) = f (p : O) ^ d.degree * coeff d L) :
    MvPowerSeries.map f H = rescale (fun _ ↦ (p : K)) L := by
  ext d
  rw [coeff_map, hH d, coeff_rescale, map_natCast]
  congr 1
  rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply]

theorem map_injective_of_injective (hf : Function.Injective f) :
    Function.Injective (MvPowerSeries.map (σ := ι) f) := fun φ ψ h ↦ by
  ext d; exact hf (by rw [← coeff_map, ← coeff_map, h])

theorem rescale_const_eq_subst (c : K) (L : MvPowerSeries ι K) :
    rescale (fun _ ↦ c) L = subst (fun j ↦ c • X j) L := by
  rw [rescale_eq_subst]; rfl

end Helpers

section

variable {O : Type*} [CommRing O] {ι : Type*}

theorem _root_.MvPowerSeries.subst_rescale {σ τ R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] {a : σ → MvPowerSeries τ S} (ha : HasSubst a) (c : σ → R)
    (f : MvPowerSeries σ R) :
    subst a (rescale c f) = subst (fun s ↦ c s • a s) f := by
  rw [rescale_eq_subst, subst_comp_subst_apply (HasSubst.smul_X c) ha]
  simp [subst_smul ha, subst_X ha]

theorem _root_.MvPowerSeries.rescale_subst {σ τ R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] {a : σ → MvPowerSeries τ S} (ha : HasSubst a) (c : τ → S)
    (f : MvPowerSeries σ R) :
    rescale c (subst a f) = subst (fun s ↦ rescale c (a s)) f := by
  simp_rw [rescale_eq_subst, subst_comp_subst_apply ha (HasSubst.smul_X c)]

theorem _root_.MvPowerSeries.rescale_X {σ R : Type*} [CommSemiring R] (a : σ → R) (s : σ) :
    rescale a (X s) = C (a s) * X s := by
  classical
  ext d
  simp only [coeff_rescale, coeff_C_mul, coeff_X]
  split_ifs with h <;> simp [h]

theorem subst_descent [Finite ι] {K : Type*} [Field K] {f : O →+* K} {p : ℕ}
    (hf : Function.Injective f)
    {HL HE Hh : ι → MvPowerSeries ι O} {Lg : ι → MvPowerSeries ι K} {E : MvPowerSeries ι K} {i : ι}
    (hHL : ∀ j, MvPowerSeries.map f (HL j) = rescale (fun _ ↦ (p : K)) (Lg j))
    (hHE : MvPowerSeries.map f (HE i) = rescale (fun _ ↦ (p : K)) E)
    (hHh : ∀ j, (p : O) • Hh j = HL j) (hHh0 : ∀ j, constantCoeff (Hh j) = 0)
    (hLg : HasSubst Lg) (hcomp : subst Lg E = X i) :
    subst Hh (HE i) = (p : O) • X i := by
  have hHhs : HasSubst Hh := hasSubst_of_constantCoeff_zero hHh0
  apply map_injective_of_injective hf
  rw [map_subst hHhs, hHE, subst_rescale (hHhs.map f)]
  simp_rw [← map_natCast_smul (MvPowerSeries.map f) O K, hHh, hHL, ← rescale_subst hLg, hcomp]
  simp [rescale_X, smul_eq_C_mul]

theorem decay_nsmul [TopologicalSpace O] [IsTopologicalRing O] {h : MvPowerSeries ι O} (n : ℕ)
    (hh : Tendsto (fun d ↦ coeff d h) cofinite (𝓝 0)) :
    Tendsto (fun d ↦ coeff d (n • h)) cofinite (𝓝 0) := by
  simpa only [map_nsmul, smul_zero] using hh.const_smul n

theorem decay_X [TopologicalSpace O] (i : ι) :
    Tendsto (fun d ↦ coeff d (X i : MvPowerSeries ι O)) cofinite (𝓝 0) := by
  classical
  refine tendsto_nhds_of_eventually_eq ?_
  rw [eventually_cofinite]
  refine (Set.finite_singleton (Finsupp.single i 1)).subset fun d hd ↦ ?_
  simp only [Set.mem_ofPred_eq] at hd
  simp only [Set.mem_singleton_iff]
  by_contra hne; exact hd (by rw [coeff_X, ite_eq_right hne])

theorem tendsto_cancel_smul [IsDomain O] [IsLocalRing O] [TopologicalSpace O]
    [Fact (IsAdic (maximalIdeal O))] {p : ℕ} {g : (ι →₀ ℕ) → O}
    (hpm : maximalIdeal O = Ideal.span {(p : O)}) (hp0 : (p : O) ≠ 0)
    (hg : Tendsto (fun d ↦ (p : O) * g d) cofinite (𝓝 0)) :
    Tendsto g cofinite (𝓝 0) := by
  rw [(Fact.out : IsAdic (maximalIdeal O)).hasBasis_nhds_zero.tendsto_right_iff] at hg ⊢
  intro k _
  filter_upwards [hg (k + 1) trivial] with d hd
  rw [hpm, Ideal.span_singleton_pow, SetLike.mem_coe, Ideal.mem_span_singleton] at hd ⊢
  obtain ⟨w, hw⟩ := hd
  exact ⟨w, mul_left_cancel₀ hp0 (by rw [hw, pow_succ]; ring)⟩

end

section

variable {O : Type*} [CommRing O] [IsLocalRing O] [UniformSpace O]
  [Fact (IsAdic (maximalIdeal O))] [IsUniformAddGroup O] [CompleteSpace O] [T2Space O]
  [IsTopologicalRing O] {ι : Type*}

theorem evalT_nsmul (z : ι → O) (n : ℕ) {h : MvPowerSeries ι O}
    (hh : Tendsto (fun d ↦ coeff d h) cofinite (𝓝 0)) :
    evalT z (n • h) = n • evalT z h := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, succ_nsmul, evalT_add z (decay_nsmul n hh) hh, ih]

theorem evalT_natCast_smul (z : ι → O) (n : ℕ) {h : MvPowerSeries ι O}
    (hh : Tendsto (fun d ↦ coeff d h) cofinite (𝓝 0)) :
    evalT z ((n : O) • h) = (n : O) • evalT z h := by
  rw [Nat.cast_smul_eq_nsmul, evalT_nsmul z n hh, Nat.cast_smul_eq_nsmul]

end

variable {O : Type*} [CommRing O] [IsDomain O] [IsLocalRing O] [UniformSpace O]
  [Fact (IsAdic (maximalIdeal O))] [IsUniformAddGroup O] [CompleteSpace O] [T2Space O]
  [IsTopologicalRing O] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {K : Type*} [Field K] [CharZero K] {f : O →+* K} {p : ℕ}

theorem _root_.MvPowerSeries.exists_smul_eq_of_dvd_coeff {σ R : Type*} [Semiring R] {a : R}
    {H : MvPowerSeries σ R} (h : ∀ d, a ∣ coeff d H) : ∃ G : MvPowerSeries σ R, a • G = H := by
  choose c hc using h
  exact ⟨c, MvPowerSeries.ext fun d ↦ (hc d).symm⟩

theorem constantCoeff_eq_zero_of_scaled_log {R L σ : Type*} [CommRing R] [Field L] [Fintype σ]
    [DecidableEq σ] {Φ : FormalGroupLaw R σ} {f : R →+* L} {p : ℕ} (hf : Function.Injective f)
    {H : MvPowerSeries σ R} {i : σ}
    (hH : ∀ d, f (coeff d H) = f (p : R) ^ d.degree * coeff d ((Φ.map f).log i)) :
    constantCoeff H = 0 :=
  hf (by simpa [coeff_zero_eq_constantCoeff_apply, (Φ.map f).constantCoeff_log] using hH 0)

/-- The integral form `H` of the `p`-scaled logarithm (`f (coeff_d H) = f(p)^{deg d} · coeff_d Λ`)
has all its coefficients divisible by `p`, so `H = p • G` with `G` integral. -/
theorem natCast_dvd_coeff_of_scaled_log {R L σ : Type*} [CommRing R] [IsLocalRing R] [Field L]
    [Fintype σ] [DecidableEq σ] {Φ : FormalGroupLaw R σ} {f : R →+* L} {p : ℕ} (hp : p.Prime)
    (hpmem : (p : R) ∈ maximalIdeal R) (hf : Function.Injective f) (hfp : f (p : R) ≠ 0)
    {H : MvPowerSeries σ R} {i : σ}
    (hH : ∀ d, f (coeff d H) = f (p : R) ^ d.degree * coeff d ((Φ.map f).log i)) (d : σ →₀ ℕ) :
    (p : R) ∣ coeff d H := by
  rcases eq_or_ne d 0 with rfl | hd0
  · simp [coeff_zero_eq_constantCoeff_apply, constantCoeff_eq_zero_of_scaled_log hf hH]
  obtain ⟨c, hc⟩ := Φ.coeff_log_map_scale hp hpmem f hfp i d
  rw [hf ((hH d).trans hc)]
  refine dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.sub_ne_zero_of_lt ?_)) c
  exact Nat.multiplicity_lt_self (mt (Finsupp.degree_eq_zero_iff d).mp hd0)

/-- If substituting `G` into `E` gives `n • X` with `n` regular, then evaluation of `G` is
injective: evaluating the identity recovers `n • y` from `(evalT y (G i))ᵢ`. -/
theorem injective_evalT_of_subst_eq_natCast_smul_X {R σ : Type*} [CommRing R] [IsLocalRing R]
    [UniformSpace R] [Fact (IsAdic (maximalIdeal R))] [IsUniformAddGroup R] [CompleteSpace R]
    [T2Space R] [IsTopologicalRing R] {G E : σ → MvPowerSeries σ R} {n : ℕ}
    (hn : IsSMulRegular R (n : R)) (hG : HasSubst G)
    (hGd : ∀ i, Tendsto (fun d ↦ coeff d (G i)) cofinite (𝓝 0))
    (hEd : ∀ i, Tendsto (fun d ↦ coeff d (E i)) cofinite (𝓝 0))
    (h : ∀ i, subst G (E i) = (n : R) • X i) :
    Function.Injective fun y : σ → R ↦ fun i ↦ evalT y (G i) := by
  have hE (y : σ → R) (i : σ) : evalT (fun s ↦ evalT y (G s)) (E i) = (n : R) • y i := by
    rw [← evalT_subst y hG (hEd i) hGd, h i, evalT_natCast_smul y n (decay_X i), evalT_X]
  intro y y' hyy
  funext i
  exact hn (by simpa only [hE] using congr(evalT $hyy (E i)))

open scoped Classical in
/-- **Injectivity of the formal logarithm** on `(pO)ⁿ` (`p` odd, unramified `𝔪 = pO`).
The `p`-scaled log `HL` (with `f(coeff_d HL) = f(p)^{deg d} · coeff_d Λ`) has injective
evaluation map `y ↦ (evalT y (HL i))ᵢ`; hence `Λ` is injective on `(pO)ⁿ`. -/
theorem log_injective (hp : p.Prime) (hp2 : p ≠ 2)
    (hpm : maximalIdeal O = Ideal.span {(p : O)}) (hf : Function.Injective f)
    (Φ : FormalGroupLaw O ι) :
    ∃ HL : ι → MvPowerSeries ι O,
      (∀ i d, f (coeff d (HL i)) = f (p : O) ^ d.degree * coeff d ((Φ.map f).log i)) ∧
      Function.Injective fun y : ι → O ↦ (fun i ↦ evalT y (HL i)) := by
  have hpmem : (p : O) ∈ maximalIdeal O := hpm ▸ Ideal.mem_span_singleton_self _
  have hfp : f (p : O) ≠ 0 := by simpa using hp.ne_zero
  have hp0 : (p : O) ≠ 0 := fun h ↦ hfp (by rw [h, map_zero])
  choose HL hHL_scale hHL_decay using fun i ↦ Φ.exists_integral_scaled_log hp hpmem f hfp i
  choose HE hHE_scale hHE_decay using fun i ↦ Φ.exp_converges hp hp2 hpmem hfp i
  refine ⟨HL, hHL_scale, ?_⟩
  choose Hh hHh using fun i ↦ MvPowerSeries.exists_smul_eq_of_dvd_coeff
    (natCast_dvd_coeff_of_scaled_log hp hpmem hf hfp (hHL_scale i))
  have hHh0 (i : ι) : constantCoeff (Hh i) = 0 := (smul_eq_zero_iff_right hp0).mp <| by
    rw [← constantCoeff_smul, hHh i, constantCoeff_eq_zero_of_scaled_log hf (hHL_scale i)]
  have hHh_decay (i : ι) : Tendsto (fun d ↦ coeff d (Hh i)) cofinite (𝓝 0) :=
    tendsto_cancel_smul hpm hp0 (by simpa [← hHh i] using hHL_decay i)
  have hinj := injective_evalT_of_subst_eq_natCast_smul_X (IsSMulRegular.of_ne_zero hp0)
    (hasSubst_of_constantCoeff_zero hHh0) hHh_decay hHE_decay fun i ↦
      subst_descent hf (fun j ↦ map_eq_rescale (hHL_scale j)) (map_eq_rescale (hHE_scale i))
        hHh hHh0 (hasSubst_of_constantCoeff_zero (Φ.map f).constantCoeff_log)
        ((Φ.map f).exp_comp_log i)
  intro y y' hyy
  refine hinj (funext fun i ↦ mul_left_cancel₀ hp0 ?_)
  simpa [← hHh i, evalT_natCast_smul _ p (hHh_decay i)] using congrFun hyy i

/-! ### The p-scaled formal group law -/

section ScaledF

variable {O : Type*} [CommRing O] {ι : Type*} (Φ : FormalGroupLaw O ι) (p : ℕ)

/-- The `p`-scaled formal group law: `F(pX, pY)/p`, integral because `F` has no constant
term. Its coefficients decay `p`-adically, so it evaluates on all of `Oⁿ × Oⁿ`. -/
noncomputable def scaledF (j : ι) : MvPowerSeries (ι ⊕ ι) O :=
  fun d ↦ (p : O) ^ (d.degree - 1) * coeff d (Φ.F j)

@[simp]
theorem coeff_scaledF (j : ι) (d : ι ⊕ ι →₀ ℕ) :
    coeff d (Φ.scaledF p j) = (p : O) ^ (d.degree - 1) * coeff d (Φ.F j) := rfl

theorem constantCoeff_scaledF (j : ι) : constantCoeff (Φ.scaledF p j) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_scaledF, map_zero Finsupp.degree,
    coeff_zero_eq_constantCoeff_apply, Φ.zero_constantCoeff, mul_zero]

variable [Finite ι] in
theorem hasSubst_scaledF : MvPowerSeries.HasSubst (Φ.scaledF p) :=
  hasSubst_of_constantCoeff_zero fun j ↦ Φ.constantCoeff_scaledF p j

end ScaledF

section ScaledFTop

variable {O : Type*} [CommRing O] [IsLocalRing O] [UniformSpace O]
  [Fact (IsAdic (maximalIdeal O))] {ι : Type*} [Finite ι]
  (Φ : FormalGroupLaw O ι) {p : ℕ}

/-- The coefficients of the scaled group law tend to zero. -/
theorem decay_scaledF (hpm : maximalIdeal O = Ideal.span {(p : O)}) (j : ι) :
    Tendsto (fun d ↦ coeff d (Φ.scaledF p j)) cofinite (𝓝 0) := by
  have hpmem : (p : O) ∈ maximalIdeal O := hpm ▸ Ideal.mem_span_singleton_self _
  refine MvPSeries.tendsto_coeff_zero_of_mem_pow
    (fun d ↦ Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hpmem _)) ?_
  exact (tendsto_sub_atTop_nat 1).comp Finsupp.tendsto_degree_cofinite

end ScaledFTop

section Descent

variable {O : Type*} [CommRing O] {ι : Type*} [Finite ι] {K : Type*} [Field K]
  {f : O →+* K} {p : ℕ} (Φ : FormalGroupLaw O ι)

private lemma subst_smulX_subst_X_comp (e : ι → ι ⊕ ι) (L : MvPowerSeries ι K) :
    MvPowerSeries.subst (fun t : ι ⊕ ι ↦ (p : K) • (X t : MvPowerSeries (ι ⊕ ι) K))
        (MvPowerSeries.subst (fun s : ι ↦ (X (e s) : MvPowerSeries (ι ⊕ ι) K)) L)
      = MvPowerSeries.subst
          (fun s : ι ↦ (p : K) • (X (e s) : MvPowerSeries (ι ⊕ ι) K)) L := by
  have he : HasSubst fun s : ι ↦ (X (e s) : MvPowerSeries (ι ⊕ ι) K) :=
    hasSubst_of_constantCoeff_zero fun s ↦ by simp
  have hpX2 : HasSubst fun t : ι ⊕ ι ↦ (p : K) • (X t : MvPowerSeries (ι ⊕ ι) K) :=
    hasSubst_of_constantCoeff_zero fun s ↦ by simp
  rw [subst_comp_subst_apply he hpX2]
  congr 1
  funext s
  rw [subst_X hpX2]

private lemma map_subst_X_comp (e : ι → ι ⊕ ι) {H : MvPowerSeries ι O} {L : MvPowerSeries ι K}
    (hH : MvPowerSeries.map f H = rescale (fun _ ↦ (p : K)) L) :
    MvPowerSeries.map f
        (MvPowerSeries.subst (fun s : ι ↦ (X (e s) : MvPowerSeries (ι ⊕ ι) O)) H)
      = MvPowerSeries.subst
          (fun s : ι ↦ (p : K) • (X (e s) : MvPowerSeries (ι ⊕ ι) K)) L := by
  have heO : HasSubst fun s : ι ↦ (X (e s) : MvPowerSeries (ι ⊕ ι) O) :=
    hasSubst_of_constantCoeff_zero fun s ↦ by simp
  have heK : HasSubst fun s : ι ↦ (X (e s) : MvPowerSeries (ι ⊕ ι) K) :=
    hasSubst_of_constantCoeff_zero fun s ↦ by simp
  have hpX : HasSubst fun j : ι ↦ (p : K) • (X j : MvPowerSeries ι K) :=
    hasSubst_of_constantCoeff_zero fun s ↦ by simp
  have hXe : (fun s : ι ↦ MvPowerSeries.map f (X (e s) : MvPowerSeries (ι ⊕ ι) O))
      = fun s : ι ↦ (X (e s) : MvPowerSeries (ι ⊕ ι) K) :=
    funext fun s ↦ MvPowerSeries.map_X f (e s)
  rw [map_subst heO, hXe, hH, rescale_const_eq_subst, subst_comp_subst_apply hpX heK]
  congr 1
  funext s
  rw [subst_smul heK, subst_X heK]

/-- The `p`-scaled formal group law is the `p`-rescaling of `F`, over the fraction
field. -/
theorem map_scaledF_smul (j : ι) :
    (p : K) • MvPowerSeries.map f (Φ.scaledF p j)
      = rescale (fun _ ↦ (p : K)) ((Φ.map f).F j) := by
  ext d
  rw [MvPowerSeries.coeff_smul, coeff_map, coeff_scaledF, coeff_rescale, map_mul, map_pow,
    map_natCast, Finsupp.prod, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply]
  have hF : (Φ.map f).F j = MvPowerSeries.map f (Φ.F j) := rfl
  rcases Nat.eq_zero_or_pos d.degree with h0 | hpos
  · obtain rfl : d = 0 := (Finsupp.degree_eq_zero_iff d).mp h0
    simp [coeff_zero_eq_constantCoeff_apply, Φ.zero_constantCoeff j]
  · rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hpos, hF, coeff_map]

end Descent

section DescentLog

variable {O : Type*} [CommRing O] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {K : Type*} [Field K] {f : O →+* K} {p : ℕ} (Φ : FormalGroupLaw O ι)

/-- The `p`-scaled logarithms over `O` are uniquely determined by their scaling relation
(the base-change map `f` is injective), so the packages produced by
`ChabautyColeman.FormalGroupLaw.log_injective` and
`ChabautyColeman.FormalGroupLaw.log_addHom` contain the same series. -/
theorem scaled_log_unique (hf : Function.Injective f) {HL HL' : ι → MvPowerSeries ι O}
    (h : ∀ i d, f (coeff d (HL i)) = f (p : O) ^ d.degree * coeff d ((Φ.map f).log i))
    (h' : ∀ i d, f (coeff d (HL' i)) = f (p : O) ^ d.degree * coeff d ((Φ.map f).log i)) :
    HL = HL' :=
  funext fun i ↦ MvPowerSeries.ext fun d ↦ hf ((h i d).trans (h' i d).symm)

variable [CharZero K]

/-- The descended additivity identity: the `p`-scaled logarithm is additive for the
`p`-scaled formal group law, over `O`. -/
theorem subst_scaledF_descent (hf : Function.Injective f)
    {HL : ι → MvPowerSeries ι O}
    (hHL : ∀ j, MvPowerSeries.map f (HL j)
      = rescale (fun _ ↦ (p : K)) ((Φ.map f).log j)) (i : ι) :
    MvPowerSeries.subst (Φ.scaledF p) (HL i)
      = MvPowerSeries.subst
          (fun s : ι ↦ (X (Sum.inl s) : MvPowerSeries (ι ⊕ ι) O)) (HL i)
        + MvPowerSeries.subst
            (fun s : ι ↦ (X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) O)) (HL i) := by
  apply map_injective_of_injective hf
  rw [map_add, map_subst_X_comp Sum.inl (hHL i), map_subst_X_comp Sum.inr (hHL i),
    map_subst (Φ.hasSubst_scaledF p), hHL, subst_rescale ((Φ.hasSubst_scaledF p).map f)]
  simp only [Φ.map_scaledF_smul]
  rw [← rescale_subst (Φ.map f).hasSubst_F, (Φ.map f).log_subst_F i, map_add]
  simp [rescale_const_eq_subst, subst_smulX_subst_X_comp]

end DescentLog

/-! ### The homomorphism property of the logarithm -/

section AddHom

variable {O : Type*} [CommRing O] [IsLocalRing O] [UniformSpace O]
  [Fact (IsAdic (maximalIdeal O))] [IsUniformAddGroup O] [CompleteSpace O] [T2Space O]
  [IsTopologicalRing O] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {K : Type*} [Field K] [CharZero K] {f : O →+* K} {p : ℕ}

theorem _root_.ChabautyColeman.MvPSeries.evalT_rename {σ τ : Type*} {e : σ → τ}
    [TendstoCofinite e] (z : τ → O) {h : MvPowerSeries σ O}
    (hh : Tendsto (fun d ↦ coeff d h) cofinite (𝓝 0)) :
    evalT z (rename e h) = evalT (z ∘ e) h := by
  rw [rename_eq_subst, evalT_subst z (HasSubst.X_comp e) hh fun s ↦ decay_X _]
  simp [Function.comp_def]

open MvPSeries in
/-- **The formal logarithm is a homomorphism** on `(pO)ⁿ` (`p` odd, unramified `𝔪 = pO`):
the `p`-scaled log `HL` turns the (everywhere-convergent) `p`-scaled formal group sum
into addition. Together with `ChabautyColeman.FormalGroupLaw.log_injective` this makes
`Λ` an injective group homomorphism on `(pO)ⁿ`. -/
theorem log_addHom (hp : p.Prime)
    (hpm : maximalIdeal O = Ideal.span {(p : O)}) (hf : Function.Injective f)
    (Φ : FormalGroupLaw O ι) :
    ∃ HL : ι → MvPowerSeries ι O,
      (∀ i d, f (coeff d (HL i)) = f (p : O) ^ d.degree * coeff d ((Φ.map f).log i)) ∧
      ∀ (y z : ι → O) (i : ι),
        evalT (fun j ↦ evalT (Sum.elim y z) (Φ.scaledF p j)) (HL i)
          = evalT y (HL i) + evalT z (HL i) := by
  have hpmem : (p : O) ∈ maximalIdeal O := hpm ▸ Ideal.mem_span_singleton_self _
  have hfp : f (p : O) ≠ 0 := by simpa using hp.ne_zero
  choose HL hHL_scale hHL_decay using fun i ↦ Φ.exists_integral_scaled_log hp hpmem f hfp i
  refine ⟨HL, hHL_scale, fun y z i ↦ ?_⟩
  have := tendstoCofinite_of_injective (Sum.inl_injective (α := ι) (β := ι))
  have := tendstoCofinite_of_injective (Sum.inr_injective (α := ι) (β := ι))
  rw [← evalT_subst (Sum.elim y z) (Φ.hasSubst_scaledF p) (hHL_decay i) (Φ.decay_scaledF hpm),
    Φ.subst_scaledF_descent hf (fun j ↦ map_eq_rescale (hHL_scale j)) i,
    ← Function.comp_def X Sum.inl, ← Function.comp_def X Sum.inr, ← rename_eq_subst,
    ← rename_eq_subst, evalT_add _ (decay_rename Sum.inl_injective (hHL_decay i))
      (decay_rename Sum.inr_injective (hHL_decay i)), evalT_rename _ (hHL_decay i),
    evalT_rename _ (hHL_decay i), Sum.elim_comp_inl, Sum.elim_comp_inr]

end AddHom

/-! ### The canonical scaled logarithm -/

section ScaledLogDef

variable {O : Type*} [CommRing O] [IsLocalRing O] [UniformSpace O]
  [Fact (IsAdic (maximalIdeal O))] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {K : Type*} [Field K] {f : O →+* K} {p : ℕ} (Φ : FormalGroupLaw O ι)

/-- The `p`-scaled logarithm of a formal group law, as a power series over `O`: the
integral form of `Λ(pU)`, so that `y ↦ evalT y (scaledLog i)` represents `Λ(p·y)`. -/
noncomputable def scaledLog (hp : p.Prime) (hpmem : (p : O) ∈ maximalIdeal O)
    (f : O →+* K) (hfp : f (p : O) ≠ 0) (i : ι) : MvPowerSeries ι O :=
  (Φ.exists_integral_scaled_log hp hpmem f hfp i).choose

theorem coeff_scaledLog_map (hp : p.Prime) (hpmem : (p : O) ∈ maximalIdeal O)
    (hfp : f (p : O) ≠ 0) (i : ι) (d : ι →₀ ℕ) :
    f (coeff d (Φ.scaledLog hp hpmem f hfp i))
      = f (p : O) ^ d.degree * coeff d ((Φ.map f).log i) :=
  (Φ.exists_integral_scaled_log hp hpmem f hfp i).choose_spec.1 d

theorem decay_scaledLog (hp : p.Prime) (hpmem : (p : O) ∈ maximalIdeal O)
    (hfp : f (p : O) ≠ 0) (i : ι) :
    Tendsto (fun d ↦ coeff d (Φ.scaledLog hp hpmem f hfp i)) cofinite (𝓝 0) :=
  (Φ.exists_integral_scaled_log hp hpmem f hfp i).choose_spec.2

end ScaledLogDef

section ScaledLogEval

variable {O : Type*} [CommRing O] [IsLocalRing O] [UniformSpace O]
  [Fact (IsAdic (maximalIdeal O))] [IsUniformAddGroup O] [CompleteSpace O] [T2Space O]
  [IsTopologicalRing O] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {K : Type*} [Field K] [CharZero K] {f : O →+* K} {p : ℕ} (Φ : FormalGroupLaw O ι)

/-- **Injectivity of the formal logarithm**, for the canonical scaled log. -/
theorem evalT_scaledLog_injective [IsDomain O] (hp : p.Prime) (hp2 : p ≠ 2)
    (hpm : maximalIdeal O = Ideal.span {(p : O)}) (hf : Function.Injective f)
    (hpmem : (p : O) ∈ maximalIdeal O) (hfp : f (p : O) ≠ 0) :
    Function.Injective
      fun y : ι → O ↦ (fun i ↦ evalT y (Φ.scaledLog hp hpmem f hfp i)) := by
  obtain ⟨HL, hsc, hinj⟩ := Φ.log_injective hp hp2 hpm hf
  have hEq : Φ.scaledLog hp hpmem f hfp = HL :=
    Φ.scaled_log_unique hf (fun i d ↦ Φ.coeff_scaledLog_map hp hpmem hfp i d) hsc
  rw [hEq]
  exact hinj

/-- **Additivity of the formal logarithm**, for the canonical scaled log. -/
theorem evalT_scaledLog_add (hp : p.Prime)
    (hpm : maximalIdeal O = Ideal.span {(p : O)}) (hf : Function.Injective f)
    (hpmem : (p : O) ∈ maximalIdeal O) (hfp : f (p : O) ≠ 0) (y z : ι → O) (i : ι) :
    evalT (fun j ↦ evalT (Sum.elim y z) (Φ.scaledF p j))
        (Φ.scaledLog hp hpmem f hfp i)
      = evalT y (Φ.scaledLog hp hpmem f hfp i)
        + evalT z (Φ.scaledLog hp hpmem f hfp i) := by
  obtain ⟨HL, hsc, hadd⟩ := Φ.log_addHom hp hpm hf
  have hEq : Φ.scaledLog hp hpmem f hfp = HL :=
    Φ.scaled_log_unique hf (fun i d ↦ Φ.coeff_scaledLog_map hp hpmem hfp i d) hsc
  rw [hEq]
  exact hadd y z i

end ScaledLogEval

section ScaledFEval

variable {O : Type*} [CommRing O] [IsLocalRing O] [UniformSpace O]
  [Fact (IsAdic (maximalIdeal O))] [IsUniformAddGroup O] [CompleteSpace O] [T2Space O]
  [IsTopologicalRing O] {ι : Type*} [Finite ι] (Φ : FormalGroupLaw O ι)

/-! ### Evaluation of the scaled group law at scaled points -/

theorem _root_.Finsupp.prod_mul_pow_eq_pow_degree_mul {σ M : Type*} [CommMonoid M]
    (d : σ →₀ ℕ) (c : M) (y : σ → M) :
    (d.prod fun s k ↦ (c * y s) ^ k) = c ^ d.degree * d.prod fun s k ↦ y s ^ k := by
  simp_rw [mul_pow, Finsupp.prod_mul]
  rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply]

theorem natCast_mul_coeff_scaledF {R : Type*} [CommRing R] {κ : Type*}
    (Ψ : FormalGroupLaw R κ) (n : ℕ) (j : κ) (d : κ ⊕ κ →₀ ℕ) :
    (n : R) * coeff d (Ψ.scaledF n j) = (n : R) ^ d.degree * coeff d (Ψ.F j) := by
  rcases Nat.eq_zero_or_pos d.degree with h0 | hpos
  · obtain rfl : d = 0 := (Finsupp.degree_eq_zero_iff d).mp h0
    simp [coeff_zero_eq_constantCoeff_apply, Ψ.constantCoeff_scaledF, Ψ.zero_constantCoeff j]
  · rw [coeff_scaledF, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hpos]

/-- Evaluating the `p`-scaled group law and rescaling recovers the group law at the
`p`-scaled point: `p · (F(py, pz)/p) = F(py, pz)` at the level of `evalT`. -/
theorem natCast_mul_evalT_scaledF {p : ℕ}
    (hpm : maximalIdeal O = Ideal.span {(p : O)}) (y : ι ⊕ ι → O) (j : ι) :
    (p : O) * evalT y (Φ.scaledF p j) = evalT (fun s ↦ (p : O) * y s) (Φ.F j) := by
  have := Fintype.ofFinite ι
  rw [← smul_eq_mul, ← evalT_natCast_smul y p (Φ.decay_scaledF hpm j), evalT_eq_tsum,
    evalT_eq_tsum]
  refine tsum_congr fun d ↦ ?_
  rw [MvPowerSeries.coeff_smul, Φ.natCast_mul_coeff_scaledF, Finsupp.prod_mul_pow_eq_pow_degree_mul]
  ring

end ScaledFEval

end ChabautyColeman.FormalGroupLaw

end

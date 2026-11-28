/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
-- Vendored from the Chabauty project (`Chabauty/Series/ExpConverge.lean`).

module

public import EllipticCurves.Mathlib.Chabauty.FormalGroupLaw

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Convergence of the formal exponential

The formal exponential `Exp` of a formal group law (the compositional inverse of the
logarithm `Λ`, `ChabautyColeman.FormalGroupLaw.exp`) converges on `(pO)ⁿ` when `p` is odd.

The classical estimate is `v_p(coeff_d Exp) ≥ -(deg d - 1)/(p-1)`
(`ChabautyColeman.FormalGroupLaw.exp_bounded`), proved by strong induction on `deg d`
through the recursion `Exp = X - (Λ - X) ∘ Exp`. The bookkeeping is organised around:

* `Dexp p n = (n-1)/(p-1)`, the denominator-exponent bound, with the elementary inequality
  `(p-1) · v_p(M) ≤ M - 1` and the partition inequality `Dexp M + ∑ Dexp kᵢ ≤ Dexp (∑ kᵢ)`;
* `ChabautyColeman.IntLevel f p x k`, meaning `f(p)^k · x` is integral (in the image of `f`),
  which is additive, multiplicative (adding the levels) and monotone in `k`.

In the induction step the product `∏ᵢ Expᵢ^{mᵢ}` gains a slack `Dexp (deg m)` (partition
inequality) that exactly cancels the logarithm's `1/deg m` denominator; `(p-1) v_p(m) ≤ m-1`
closes the estimate. Scaling by `p^{deg d}` and using `deg d - Dexp(deg d) → ∞` (which needs
`p ≥ 3`) gives the integral, coefficient-decaying descent
`ChabautyColeman.FormalGroupLaw.exp_converges`.

Blueprint node: `lem:exp-converge`.
-/

@[expose] public section


open MvPowerSeries Finset Filter

namespace MvPowerSeries

variable {σ R : Type*} [CommRing R] [Finite σ] {a : σ → MvPowerSeries σ R}

/-- The compositional inverse satisfies the defining recursion `E = X - (a - X) ∘ E`. -/
theorem invSubst_eq_sub
    (ha : ∀ (i : σ) (e : σ →₀ ℕ), e.degree ≤ 1 → coeff e (a i - X i) = 0) (i : σ) :
    invSubst a i = X i - subst (invSubst a) (a i - X i) := by
  have h := subst_invSubst ha i
  have hb : HasSubst (invSubst a) := hasSubst_invSubst ha
  rw [show a i = X i + (a i - X i) by ring, subst_add hb, subst_X hb] at h
  linear_combination h

end MvPowerSeries

namespace ChabautyColeman

/-! ## The denominator-exponent bound `Dexp` -/

/-- `Dexp p n = (n-1)/(p-1)` (natural-number division, i.e. `⌊(n-1)/(p-1)⌋`): an integer
upper bound for `v_p(n!)` that bounds the `p`-power denominators of the formal exponential. -/
def Dexp (p n : ℕ) : ℕ := (n - 1) / (p - 1)

theorem Dexp_eq (p n : ℕ) : Dexp p n = (n - 1) / (p - 1) := rfl

section
variable {p : ℕ}

private theorem one_add_pred_mul_le_pow (hp : 2 ≤ p) (v : ℕ) : (p - 1) * v + 1 ≤ p ^ v := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by lia⟩
  induction v with
  | zero => simp
  | succ v ih =>
    have h1 : (q + 1) * ((q + 1 - 1) * v + 1) ≤ (q + 1) * (q + 1) ^ v := Nat.mul_le_mul_left _ ih
    calc (q + 1 - 1) * (v + 1) + 1 ≤ (q + 1) * ((q + 1 - 1) * v + 1) := by
            simp only [Nat.add_sub_cancel]
            lia
      _ ≤ (q + 1) * (q + 1) ^ v := h1
      _ = (q + 1) ^ (v + 1) := (pow_succ' (q + 1) v).symm

/-- The key elementary inequality behind the exponential estimate: `(p-1) · v_p(M) ≤ M - 1`. -/
theorem pred_mul_multiplicity_le (hp : p.Prime) {M : ℕ} (hM : 1 ≤ M) :
    (p - 1) * multiplicity p M ≤ M - 1 := by
  lia [Nat.le_of_dvd (by lia) (pow_multiplicity_dvd p M),
    one_add_pred_mul_le_pow hp.two_le (multiplicity p M)]

theorem pred_mul_Dexp_le (n : ℕ) : (p - 1) * Dexp p n ≤ n - 1 := by
  rw [Dexp_eq, mul_comm]; exact Nat.div_mul_le_self (n - 1) (p - 1)

theorem Dexp_mono {n m : ℕ} (h : n ≤ m) : Dexp p n ≤ Dexp p m :=
  Nat.div_le_div_right (Nat.sub_le_sub_right h 1)

theorem Dexp_le {n : ℕ} : Dexp p n ≤ n := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)

theorem multiplicity_le_Dexp (hp : p.Prime) {M : ℕ} (hM : 1 ≤ M) :
    multiplicity p M ≤ Dexp p M := by
  have hp2 := hp.two_le
  rw [Dexp_eq, Nat.le_div_iff_mul_le (by lia : 0 < p - 1), mul_comm]
  exact pred_mul_multiplicity_le hp hM

/-- The **partition inequality**: parts `k i ≥ 1` summing to `N` over `s.card` parts satisfy
`Dexp s.card + ∑ Dexp (k i) ≤ Dexp N`. This absorbs the logarithm's `1/deg` denominator into
the product slack. -/
theorem Dexp_card_add_sum_le (hp : 2 ≤ p) {ι : Type*} (s : Finset ι) (k : ι → ℕ)
    (hk : ∀ i ∈ s, 1 ≤ k i) :
    Dexp p s.card + ∑ i ∈ s, Dexp p (k i) ≤ Dexp p (∑ i ∈ s, k i) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp [Dexp_eq]
  have hcard1 : 1 ≤ s.card := hne.card_pos
  set N := ∑ i ∈ s, k i with hN
  have key : (∑ i ∈ s, (k i - 1)) + s.card = N := by
    have h1 : ∑ i ∈ s, ((k i - 1) + 1) = ∑ i ∈ s, k i :=
      Finset.sum_congr rfl fun i hi ↦ Nat.sub_add_cancel (hk i hi)
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h1
    lia
  have hcard : Dexp p s.card * (p - 1) ≤ s.card - 1 := by rw [mul_comm]; exact pred_mul_Dexp_le _
  have hsum : (∑ i ∈ s, Dexp p (k i)) * (p - 1) ≤ ∑ i ∈ s, (k i - 1) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ by rw [mul_comm]; exact pred_mul_Dexp_le _
  have final : (Dexp p s.card + ∑ i ∈ s, Dexp p (k i)) * (p - 1) ≤ N - 1 := by
    rw [add_mul]
    calc Dexp p s.card * (p - 1) + (∑ i ∈ s, Dexp p (k i)) * (p - 1)
        ≤ (s.card - 1) + ∑ i ∈ s, (k i - 1) := Nat.add_le_add hcard hsum
      _ = N - 1 := by lia
  rw [Dexp_eq p N]
  exact (Nat.le_div_iff_mul_le (by lia : 0 < p - 1)).mpr final

/-- For `p ≥ 3`, the gap `n - Dexp p n → ∞` (this is where `p` odd enters). -/
theorem tendsto_sub_Dexp_atTop (hp : 3 ≤ p) :
    Tendsto (fun n ↦ n - Dexp p n) atTop atTop := by
  apply tendsto_atTop_atTop_of_monotone
  · refine monotone_nat_of_le_succ fun n ↦ ?_
    have h2 : Dexp p n ≤ Dexp p (n + 1) := by
      rw [Dexp_eq, Dexp_eq]; exact Nat.div_le_div_right (by lia)
    have h3 : Dexp p (n + 1) ≤ Dexp p n + 1 := by
      rw [Dexp_eq, Dexp_eq]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · calc (n + 1 - 1) / (p - 1) = n / (p - 1) := by rw [Nat.add_sub_cancel]
          _ ≤ ((n - 1) + (p - 1)) / (p - 1) := Nat.div_le_div_right (by lia)
          _ = (n - 1) / (p - 1) + 1 := Nat.add_div_right _ (by lia)
    lia
  · intro B
    refine ⟨2 * B + 2, ?_⟩
    have hD : Dexp p (2 * B + 2) ≤ (2 * B + 2 - 1) / 2 := by
      rw [Dexp_eq]; exact Nat.div_le_div_left (by lia) (by norm_num)
    lia

end

/-! ## `p`-integrality levels -/

section
variable {O K : Type*} [CommRing O] [CommRing K] {f : O →+* K} {p : ℕ}

/-- `x : K` is *`p`-integral of level `k`* (via `f : O →+* K`) if `f(p)^k · x` lies in the
image of `f`. It is monotone in `k`, additive, and multiplicative (adding levels). -/
def IntLevel (f : O →+* K) (p : ℕ) (x : K) (k : ℕ) : Prop :=
  ∃ c : O, f (p : O) ^ k * x = f c

theorem IntLevel.zero (k : ℕ) : IntLevel f p 0 k := ⟨0, by simp⟩

theorem IntLevel.of_f (c : O) : IntLevel f p (f c) 0 := ⟨c, by simp⟩

theorem IntLevel.add {x y : K} {k : ℕ} (hx : IntLevel f p x k) (hy : IntLevel f p y k) :
    IntLevel f p (x + y) k := by
  obtain ⟨cx, hcx⟩ := hx; obtain ⟨cy, hcy⟩ := hy
  exact ⟨cx + cy, by rw [map_add, ← hcx, ← hcy, mul_add]⟩

theorem IntLevel.neg {x : K} {k : ℕ} (hx : IntLevel f p x k) : IntLevel f p (-x) k := by
  obtain ⟨cx, hcx⟩ := hx
  exact ⟨-cx, by rw [map_neg, ← hcx, mul_neg]⟩

theorem IntLevel.mul {x y : K} {j k : ℕ} (hx : IntLevel f p x j) (hy : IntLevel f p y k) :
    IntLevel f p (x * y) (j + k) := by
  obtain ⟨cx, hcx⟩ := hx; obtain ⟨cy, hcy⟩ := hy
  exact ⟨cx * cy, by rw [map_mul, ← hcx, ← hcy, pow_add]; ring⟩

theorem IntLevel.mono {x : K} {j k : ℕ} (hx : IntLevel f p x j) (hjk : j ≤ k) :
    IntLevel f p x k := by
  obtain ⟨cx, hcx⟩ := hx
  exact ⟨(p : O) ^ (k - j) * cx, by
    rw [map_mul, map_pow, ← hcx, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hjk]⟩

theorem IntLevel.sum {ι : Type*} {s : Finset ι} {g : ι → K} {k : ℕ}
    (h : ∀ i ∈ s, IntLevel f p (g i) k) : IntLevel f p (∑ i ∈ s, g i) k := by
  classical
  induction s using Finset.induction with
  | empty => simpa using IntLevel.zero k
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi ↦ h i (mem_insert_of_mem hi))

theorem IntLevel.prod {ι : Type*} {s : Finset ι} {g : ι → K} {k : ι → ℕ}
    (h : ∀ i ∈ s, IntLevel f p (g i) (k i)) :
    IntLevel f p (∏ i ∈ s, g i) (∑ i ∈ s, k i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using IntLevel.of_f (f := f) (p := p) 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (h a (mem_insert_self a s)).mul (ih fun i hi ↦ h i (mem_insert_of_mem hi))

theorem IntLevel.finsum {ι : Type*} {g : ι → K} {k : ℕ} (hfin : Function.HasFiniteSupport g)
    (h : ∀ i, IntLevel f p (g i) k) : IntLevel f p (∑ᶠ i, g i) k := by
  rw [finsum_eq_sum _ hfin]
  exact IntLevel.sum fun i _ ↦ h i

end

open IsLocalRing

namespace FormalGroupLaw

variable {O K : Type*} [CommRing O] [Field K] {ι : Type*} {f : O →+* K} {p : ℕ}

-- A product `∏ (b s)^{m s}` of series with zero constant coefficient vanishes in degree
-- `d` whenever `deg d < deg m` (its order is at least `deg m`).
private lemma coeff_prod_pow_eq_zero_of_lt {b : ι → MvPowerSeries ι K}
    (hb0 : ∀ s, constantCoeff (b s) = 0) {m d : ι →₀ ℕ} (hmd : d.degree < m.degree) :
    coeff d (m.prod fun s a ↦ b s ^ a) = 0 := by
  apply coeff_of_lt_order
  have horder : (m.degree : ℕ∞) ≤ (m.prod fun s a ↦ b s ^ a).order := by
    rw [Finsupp.prod]
    calc (m.degree : ℕ∞) = ∑ s ∈ m.support, (m s : ℕ∞) := by
          rw [Finsupp.degree_apply, Nat.cast_sum]
      _ ≤ ∑ s ∈ m.support, (b s ^ m s).order :=
          Finset.sum_le_sum fun s _ ↦ le_order_pow_of_constantCoeff_eq_zero _ (hb0 s)
      _ ≤ (∏ s ∈ m.support, b s ^ m s).order := le_order_prod _ _
  exact (mod_cast hmd : (d.degree : ℕ∞) < m.degree).trans_le horder

section
variable [IsLocalRing O] [Fintype ι] [DecidableEq ι]

/-- The coefficients of the logarithm are `Dexp`-bounded: `f(p)^{Dexp(deg m)} · coeff_m Λ`
is integral. This relaxes `coeff_log_map_padic` (denominator `p^{v_p(deg m)}`) via
`v_p(deg m) ≤ Dexp(deg m)`. -/
theorem log_coeff_level (hp : p.Prime) (hpmem : (p : O) ∈ maximalIdeal O)
    (hfp : f (p : O) ≠ 0) (Φ : FormalGroupLaw O ι) (i : ι) (m : ι →₀ ℕ) (hm : 1 ≤ m.degree) :
    IntLevel f p (coeff m ((Φ.map f).log i)) (Dexp p m.degree) :=
  (show IntLevel f p (coeff m ((Φ.map f).log i)) (multiplicity p m.degree) from
    Φ.coeff_log_map_padic hp hpmem f hfp i m).mono (multiplicity_le_Dexp hp hm)

end

/-- A product `∏ a, g a ^ m a` is a product without exponents, over the pairs `⟨a, i⟩` with
`i < m a`, i.e. over `m` read as a multiset. -/
theorem _root_.Finsupp.prod_pow_eq_prod_sigma {α M : Type*} [CommMonoid M] (m : α →₀ ℕ)
    (g : α → M) :
    (m.prod fun a e ↦ g a ^ e) = ∏ x ∈ m.support.sigma fun a ↦ range (m a), g x.1 := by
  simp [Finset.prod_sigma, Finsupp.prod]

/-- The pairs `⟨a, i⟩` with `i < m a`, i.e. `m` read as a multiset, are `m.degree` many. -/
theorem _root_.Finsupp.card_sigma_range_eq_degree {α : Type*} (m : α →₀ ℕ) :
    #(m.support.sigma fun a ↦ range (m a)) = m.degree := by
  simp [Finset.card_sigma, Finsupp.degree_apply]

/-- The degree-`d` coefficient of a product `∏ᵢ (b i)^{mᵢ}` of `Dexp`-bounded series (below
degree `N`, with zero constant term) is bounded at level `Dexp N - Dexp (deg m)`. The slack
`Dexp (deg m)` is what absorbs the logarithm's `1/deg m` denominator. -/
private theorem prod_bound (hp2 : 2 ≤ p) {b : ι → MvPowerSeries ι K}
    (hb0 : ∀ s, constantCoeff (b s) = 0) {N : ℕ}
    (hbN : ∀ (s : ι) (e : ι →₀ ℕ), e.degree < N → IntLevel f p (coeff e (b s)) (Dexp p e.degree))
    (m : ι →₀ ℕ) (hm2 : 2 ≤ m.degree) {d : ι →₀ ℕ} (hd : d.degree = N) :
    IntLevel f p (coeff d (m.prod fun s e ↦ b s ^ e)) (Dexp p N - Dexp p m.degree) := by
  classical
  rw [Finsupp.prod_pow_eq_prod_sigma, coeff_prod, ← m.card_sigma_range_eq_degree]
  set T := m.support.sigma fun a ↦ range (m a)
  refine IntLevel.sum fun l hl ↦ ?_
  by_cases hzero : ∃ x ∈ T, l x = 0
  · obtain ⟨x, hxT, hx⟩ := hzero
    rw [Finset.prod_eq_zero hxT (by rw [hx, coeff_zero_eq_constantCoeff_apply, hb0])]
    exact IntLevel.zero _
  push Not at hzero
  have hdeg1 (x) (hx : x ∈ T) : 1 ≤ (l x).degree :=
    Nat.pos_of_ne_zero <| mt (Finsupp.degree_eq_zero_iff _).mp (hzero x hx)
  have hsum : ∑ x ∈ T, (l x).degree = N := by
    rw [← map_sum, (mem_finsuppAntidiag.mp hl).1, hd]
  refine (IntLevel.prod fun x hx ↦ hbN x.1 (l x) ?_).mono ?_
  · obtain ⟨y, hy, hyx⟩ := T.exists_mem_ne (by lia [m.card_sigma_range_eq_degree]) x
    rw [← hsum]
    exact single_lt_sum (f := fun x ↦ (l x).degree) hyx hx hy (hdeg1 y hy) fun _ _ _ ↦ zero_le
  · lia [Dexp_card_add_sum_le hp2 T _ hdeg1]

variable [IsLocalRing O] [Fintype ι] [DecidableEq ι]

theorem _root_.ChabautyColeman.IntLevel.sub {O K : Type*} [CommRing O] [CommRing K]
    {f : O →+* K} {p : ℕ} {x y : K} {k : ℕ} (hx : IntLevel f p x k) (hy : IntLevel f p y k) :
    IntLevel f p (x - y) k :=
  sub_eq_add_neg x y ▸ hx.add hy.neg

theorem _root_.ChabautyColeman.IntLevel.coeff_X {O K σ : Type*} [CommRing O] [CommRing K]
    {f : O →+* K} {p : ℕ} (d : σ →₀ ℕ) (j : σ) (k : ℕ) :
    IntLevel f p (coeff d (X j : MvPowerSeries σ K)) k := by
  rw [← map_X f, coeff_map]
  exact (IntLevel.of_f _).mono k.zero_le

/-- **The exponential coefficient bound**: `f(p)^{Dexp(deg d)} · coeff_d Exp` is integral,
i.e. `v_p(coeff_d Exp) ≥ -(deg d - 1)/(p-1)`. Proved by strong induction on `deg d` through
the recursion `Exp = X - (Λ - X) ∘ Exp`; the product slack `Dexp(deg m)` cancels the
logarithm's `1/deg m`, and `(p-1)·v_p(m) ≤ m - 1` closes the step. -/
theorem exp_bounded (hp : p.Prime) (hpmem : (p : O) ∈ maximalIdeal O) (hfp : f (p : O) ≠ 0)
    (Φ : FormalGroupLaw O ι) (i : ι) (d : ι →₀ ℕ) :
    IntLevel f p (coeff d ((Φ.map f).exp i)) (Dexp p d.degree) := by
  induction hN : d.degree using Nat.strong_induction_on generalizing i d with
  | _ N ih =>
    subst hN
    have ha := (Φ.map f).log_sub_X_order
    have hsubst := hasSubst_invSubst ha
    rw [exp, invSubst_eq_sub ha, map_sub, coeff_subst hsubst]
    refine (IntLevel.coeff_X ..).sub (.finsum (coeff_subst_finite hsubst _ d) fun m ↦ ?_)
    rcases lt_or_ge m.degree 2 with hm | hm2
    · rw [ha i m (by lia), zero_smul]
      exact .zero _
    rcases lt_or_ge d.degree m.degree with hmd | hmd
    · rw [coeff_prod_pow_eq_zero_of_lt (constantCoeff_invSubst ha) hmd, smul_zero]
      exact .zero _
    rw [smul_eq_mul, map_sub]
    refine (((log_coeff_level hp hpmem hfp Φ i m (by lia)).sub (.coeff_X ..)).mul
      (prod_bound hp.two_le (constantCoeff_invSubst ha) (fun s e he ↦ ih _ he s e rfl) m hm2
        rfl)).mono ?_
    lia [Dexp_mono (p := p) hmd]

variable [UniformSpace O] [Fact (IsAdic (maximalIdeal O))]

open Topology in
/-- **Convergence of the exponential on `(pO)ⁿ`** (`p` odd). After scaling the variables by
`p`, the exponential of the base change `f_*Φ` descends to `H ∈ O⟦U⟧` whose base change is the
`p`-scaled exponential (`f (coeff_d H) = f(p)^{deg d} · coeff_d Exp`) and whose coefficients
tend to `0`. Here `p ≥ 3` is essential: `deg d - Dexp(deg d) → ∞` needs `p - 1 ≥ 2`. -/
theorem exp_converges (hp : p.Prime) (hp2 : p ≠ 2) (hpmem : (p : O) ∈ maximalIdeal O)
    (hfp : f (p : O) ≠ 0) (Φ : FormalGroupLaw O ι) (i : ι) :
    ∃ H : MvPowerSeries ι O,
      (∀ d, f (coeff d H) = f (p : O) ^ d.degree * coeff d ((Φ.map f).exp i)) ∧
      Tendsto (fun d ↦ coeff d H) cofinite (𝓝 0) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; lia
  have hb (d : ι →₀ ℕ) : ∃ b : O,
      f b = f (p : O) ^ d.degree * coeff d ((Φ.map f).exp i)
        ∧ b ∈ maximalIdeal O ^ (d.degree - Dexp p d.degree) := by
    obtain ⟨c, hc⟩ := exp_bounded hp hpmem hfp Φ i d
    refine ⟨(p : O) ^ (d.degree - Dexp p d.degree) * c, ?_,
      Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hpmem _)⟩
    rw [map_mul, map_pow, ← hc, ← mul_assoc, ← pow_add, Nat.sub_add_cancel Dexp_le]
  choose b hb1 hb2 using hb
  exact ⟨b, fun d ↦ hb1 d, MvPSeries.tendsto_coeff_zero_of_mem_pow (h := b)
    (e := fun d ↦ d.degree - Dexp p d.degree) (fun d ↦ hb2 d)
    ((tendsto_sub_Dexp_atTop hp3).comp Finsupp.tendsto_degree_cofinite)⟩

end FormalGroupLaw

end ChabautyColeman

end

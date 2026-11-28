/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
-- Vendored from the Chabauty project (`Chabauty/ForMathlib/MvPowerSeriesComp.lean`).

module

public import EllipticCurves.Mathlib.Chabauty.MvPowerSeriesPDeriv
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Finsupp.Order
public import Mathlib.RingTheory.MvPowerSeries.Order
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

import EllipticCurves.Mathlib.Finsupp

/-!
# Compositional inverses of multivariate formal substitutions

A family `a : σ → MvPowerSeries σ R` is a formal self-map `X ↦ (a_i(X))`; composition of
two such maps is `(a ∘ b)_i = subst b (a_i)`, with the identity `X`. Associativity is
`MvPowerSeries.subst_comp_subst_apply` and the identity laws are `subst_X` and `subst_self`,
so these maps form a monoid (subject to the `HasSubst` side conditions). This file records the
resulting uniqueness of compositional inverses (`MvPowerSeries.leftInv_eq_rightInv`) and
constructs the two-sided inverse `MvPowerSeries.invSubst a` of a map with identity linear part,
`2 ≤ (a i - X i).order`, as the limit of a fixed-point iteration whose consecutive terms agree
in ever higher degree (`MvPowerSeries.add_one_le_order_subst_sub_subst`).

The last part records that `MvPowerSeries σ R` is a torsion-free `R`-module, the injectivity
of base change along an injective ring homomorphism (`MvPowerSeries.map_injective`), that ring
homomorphisms of power series rings respect inverses of series with constant coefficient `1`
(`MvPowerSeries.map_invOfUnit_of_constantCoeff_eq_one`) and how
`MvPowerSeries.rescale` and `MvPowerSeries.rename` interact with substitution
(`MvPowerSeries.rescale_const_eq_subst`, `MvPowerSeries.subst_rescale`,
`MvPowerSeries.rescale_subst`, `MvPowerSeries.subst_rename`).
-/

@[expose] public section


namespace MvPowerSeries

section Order

variable {σ R : Type*} [CommSemiring R]

/-- A product `∏ (b s)^{m s}` of series without constant terms has order at least `m.degree`;
the `Finsupp.prod` form of `MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero`. -/
theorem le_order_finsuppProd_pow_of_constantCoeff_eq_zero {τ : Type*}
    {b : τ → MvPowerSeries σ R} (hb0 : ∀ s, constantCoeff (b s) = 0) (m : τ →₀ ℕ) :
    (m.degree : ℕ∞) ≤ (m.prod fun s e ↦ b s ^ e).order := by
  rw [Finsupp.prod, Finsupp.degree_apply, Nat.cast_sum]
  exact (Finset.sum_le_sum fun s _ ↦ le_order_pow_of_constantCoeff_eq_zero _ (hb0 s)).trans
    (le_order_prod _ _)

end Order

section Composition

variable {σ R : Type*} [CommRing R] {a E F : σ → MvPowerSeries σ R}

/-- A left compositional inverse equals a right compositional inverse. If `F` is a left
inverse of `a` (`F ∘ a = X`, i.e. `subst a (F i) = X i`) and `E` is a right inverse
(`a ∘ E = X`, i.e. `subst E (a i) = X i`), then `E = F`. In particular the compositional
inverse of a formal substitution, when it exists, is unique. -/
theorem leftInv_eq_rightInv (hE : HasSubst E) (hF : HasSubst a)
    (hFa : ∀ i, subst a (F i) = X i) (haE : ∀ i, subst E (a i) = X i) :
    E = F := by
  funext i
  calc E i = subst E (X i) := (subst_X hE i).symm
    _ = subst E (subst a (F i)) := by rw [hFa]
    _ = subst (fun t ↦ subst E (a t)) (F i) := subst_comp_subst_apply hF hE (F i)
    _ = subst (X : σ → MvPowerSeries σ R) (F i) := by simp only [haE]
    _ = F i := by rw [subst_self, id]

/-- The `Finsupp.prod` form of `MvPowerSeries.add_nsmul_le_order_prod_sub_prod`: the product
`∏ (b s)^{m s}` has `m.degree` factors. -/
theorem add_nsmul_le_order_finsuppProd_sub_finsuppProd {τ : Type*}
    {b b' : τ → MvPowerSeries σ R} {n k : ℕ∞} (hb : ∀ s, k ≤ (b s).order)
    (hb' : ∀ s, k ≤ (b' s).order) (h : ∀ s, n ≤ (b s - b' s).order) (m : τ →₀ ℕ) :
    n + (m.degree - 1) • k ≤ ((m.prod fun s e ↦ b s ^ e) - m.prod fun s e ↦ b' s ^ e).order := by
  rw [Finsupp.prod_pow_eq_prod_sigma, Finsupp.prod_pow_eq_prod_sigma,
    ← m.card_sigma_range_eq_degree]
  exact add_nsmul_le_order_prod_sub_prod (fun x _ ↦ hb x.1) (fun x _ ↦ hb' x.1) fun x _ ↦ h x.1

/-- Substituting a series of order at least `2` into two families without constant terms
gains one degree of agreement: if `b s - b' s` has order at least `k` for all `s`, then
`subst b g - subst b' g` has order at least `k + 1`. This one-degree gain is what makes the
fixed-point iteration for the compositional inverse converge. -/
theorem add_one_le_order_subst_sub_subst {τ : Type*} {b b' : τ → MvPowerSeries σ R}
    (hb : HasSubst b) (hb' : HasSubst b') (hb0 : ∀ s, constantCoeff (b s) = 0)
    (hb'0 : ∀ s, constantCoeff (b' s) = 0) {k : ℕ∞} (hbb : ∀ s, k ≤ (b s - b' s).order)
    {g : MvPowerSeries τ R} (hg : 2 ≤ g.order) :
    k + 1 ≤ (subst b g - subst b' g).order := by
  refine le_order fun d hd ↦ ?_
  rw [map_sub, sub_eq_zero, coeff_subst hb, coeff_subst hb']
  refine finsum_congr fun m ↦ ?_
  rcases eq_or_ne (coeff m g) 0 with h0 | h0
  · simp [h0]
  have hm : 2 ≤ m.degree := mod_cast hg.trans (order_le h0)
  have h1 : (1 : ℕ∞) ≤ (m.degree - 1) • 1 := by
    rw [nsmul_one]
    norm_cast
    lia
  exact congr(_ • $(coeff_eq_of_lt_order_sub <| hd.trans_le <| (add_le_add le_rfl h1).trans <|
    add_nsmul_le_order_finsuppProd_sub_finsuppProd
      (fun s ↦ one_le_order_iff_constCoeff_eq_zero.mpr (hb0 s))
      (fun s ↦ one_le_order_iff_constCoeff_eq_zero.mpr (hb'0 s)) hbb m))

/-- Substituting families without constant terms does not lower the order; the
`MvPowerSeries` form of `PowerSeries.le_order_subst_left`. -/
theorem le_order_subst_left {τ S : Type*} [CommRing S] [Algebra R S]
    {b : σ → MvPowerSeries τ S} (hb : HasSubst b) (hb0 : ∀ s, constantCoeff (b s) = 0)
    (f : MvPowerSeries σ R) :
    f.order ≤ (subst b f).order :=
  (le_mul_of_one_le_left' <| le_iInf fun s ↦ one_le_order_iff_constCoeff_eq_zero.mpr (hb0 s)).trans
    (le_order_subst hb f)

section CompositionalInverse

/-- The fixed-point iteration for the compositional inverse of `a`: `iterInv 0 = X` and
`iterInv (k+1) i = X i - (a i - X i)(iterInv k)`. -/
noncomputable def iterInv (a : σ → MvPowerSeries σ R) : ℕ → σ → MvPowerSeries σ R
  | 0 => X
  | k + 1 => fun i ↦ X i - subst (iterInv a k) (a i - X i)

@[simp]
theorem iterInv_zero : iterInv a 0 = X := rfl

theorem iterInv_succ (n : ℕ) (i : σ) :
    iterInv a (n + 1) i = X i - subst (iterInv a n) (a i - X i) := rfl

/-- The compositional inverse of `a`, assembled from the stabilized coefficients of the
iteration. -/
noncomputable def invSubst (a : σ → MvPowerSeries σ R) (i : σ) : MvPowerSeries σ R :=
  fun d ↦ coeff d (iterInv a (d.degree + 1) i)

theorem coeff_invSubst (a : σ → MvPowerSeries σ R) (i : σ) (d : σ →₀ ℕ) :
    coeff d (invSubst a i) = coeff d (iterInv a (d.degree + 1) i) :=
  coeff_apply (invSubst a i) d

attribute [irreducible] invSubst

variable [Finite σ] {a : σ → MvPowerSeries σ R} (ha : ∀ i, 2 ≤ (a i - X i).order)

include ha

theorem constantCoeff_iterInv (k : ℕ) (i : σ) : constantCoeff (iterInv a k i) = 0 := by
  induction k generalizing i with
  | zero => simp [iterInv_zero]
  | succ k ih =>
    have hsub : HasSubst (iterInv a k) := hasSubst_of_constantCoeff_zero ih
    have hf : constantCoeff (a i - X i) = 0 :=
      one_le_order_iff_constCoeff_eq_zero.mp (one_le_two.trans (ha i))
    rw [iterInv_succ, map_sub, constantCoeff_X, constantCoeff_subst_eq_zero hsub ih hf, sub_zero]

theorem hasSubst_iterInv (k : ℕ) : HasSubst (iterInv a k) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_iterInv ha k)

/-- Consecutive iterates agree below one more degree each step: this is
`MvPowerSeries.add_one_le_order_subst_sub_subst` applied to the perturbation `a i - X i`. -/
theorem le_order_iterInv_succ_sub (k : ℕ) (i : σ) :
    (k + 1 : ℕ∞) ≤ (iterInv a (k + 1) i - iterInv a k i).order := by
  induction k generalizing i with
  | zero =>
    simpa [constantCoeff_iterInv ha] using
      (one_le_order_iff_constCoeff_eq_zero (f := iterInv a 1 i - iterInv a 0 i)).mpr
  | succ k ih =>
    rw [iterInv_succ (k + 1) i, iterInv_succ k i, sub_sub_sub_cancel_left, Nat.cast_succ]
    refine add_one_le_order_subst_sub_subst (hasSubst_iterInv ha _) (hasSubst_iterInv ha _)
      (constantCoeff_iterInv ha _) (constantCoeff_iterInv ha _) (fun s ↦ ?_) (ha i)
    rw [← neg_sub, order_neg]
    exact ih s

/-- Coefficient stabilization: from degree `d.degree + 1` onward the degree-`d`
coefficient of the iterates is constant. -/
theorem coeff_iterInv_stable (i : σ) (d : σ →₀ ℕ) {j : ℕ} (hj : d.degree + 1 ≤ j) :
    coeff d (iterInv a j i) = coeff d (iterInv a (d.degree + 1) i) := by
  induction j with
  | zero => lia
  | succ j ih =>
    rcases eq_or_lt_of_le hj with h | h
    · rw [← h]
    · have hd : (d.degree : ℕ∞) < j + 1 := mod_cast Nat.lt_of_succ_le h.le
      rw [coeff_eq_of_lt_order_sub (hd.trans_le (le_order_iterInv_succ_sub ha j i)), ih (by lia)]

theorem constantCoeff_invSubst (i : σ) : constantCoeff (invSubst a i) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_invSubst, coeff_zero_eq_constantCoeff_apply,
    constantCoeff_iterInv ha]

theorem hasSubst_invSubst : HasSubst (invSubst (R := R) a) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_invSubst ha)

theorem coeff_iterInv_eq_invSubst (i : σ) (d : σ →₀ ℕ) {j : ℕ} (hj : d.degree + 1 ≤ j) :
    coeff d (iterInv a j i) = coeff d (invSubst a i) := by
  rw [coeff_invSubst, coeff_iterInv_stable ha i d hj]

theorem le_order_invSubst_sub_iterInv (k : ℕ) (i : σ) :
    (k : ℕ∞) ≤ (invSubst a i - iterInv a k i).order :=
  nat_le_order fun e he ↦ by
    rw [map_sub, coeff_invSubst, coeff_iterInv_stable ha i e he, sub_self]

theorem subst_iterInv_eq (k : ℕ) (i : σ) :
    subst (iterInv a k) (a i) = iterInv a k i + X i - iterInv a (k + 1) i := by
  have h1 : iterInv a (k + 1) i = X i - subst (iterInv a k) (a i - X i) := iterInv_succ k i
  rw [← coe_substAlgHom (hasSubst_iterInv ha k), map_sub,
    coe_substAlgHom (hasSubst_iterInv ha k), subst_X (hasSubst_iterInv ha k)] at h1
  linear_combination h1

/-- **Existence** of the compositional inverse: `invSubst a` is a right inverse of `a`
(`a ∘ invSubst a = X`), for any `a` with zero constant term and identity linear part. -/
theorem subst_invSubst (i : σ) : subst (invSubst a) (a i) = X i := by
  ext d
  set k := d.degree + 1
  have hstep : coeff d (subst (invSubst a) (a i)) = coeff d (subst (iterInv a k) (a i)) := by
    refine coeff_eq_of_lt_order_sub ((Nat.cast_lt.mpr d.degree.lt_add_one).trans_le ?_)
    rw [← sub_add_cancel (a i) (X i), subst_add (hasSubst_invSubst ha),
      subst_add (hasSubst_iterInv ha k), subst_X (hasSubst_invSubst ha),
      subst_X (hasSubst_iterInv ha k), add_sub_add_comm]
    refine (le_min ?_ (le_order_invSubst_sub_iterInv ha k i)).trans min_order_le_add
    exact le_self_add.trans <| add_one_le_order_subst_sub_subst (hasSubst_invSubst ha)
      (hasSubst_iterInv ha k) (constantCoeff_invSubst ha) (constantCoeff_iterInv ha _)
      (le_order_invSubst_sub_iterInv ha k) (ha i)
  rw [hstep, subst_iterInv_eq ha k i, map_sub, map_add,
    coeff_iterInv_eq_invSubst ha i d (by lia),
    coeff_iterInv_eq_invSubst ha i d (by lia)]
  abel

/-- The compositional inverse satisfies the defining recursion `E = X - (a - X) ∘ E`. -/
theorem invSubst_eq_sub (i : σ) : invSubst a i = X i - subst (invSubst a) (a i - X i) := by
  have h := subst_invSubst ha i
  rw [show a i = X i + (a i - X i) by ring, subst_add (hasSubst_invSubst ha),
    subst_X (hasSubst_invSubst ha)] at h
  linear_combination h

/-- Each iterate `MvPowerSeries.iterInv a k i` differs from `X i` by a series of order at least
`2`, since the corrections are substitutions into `a i - X i`. -/
theorem two_le_order_iterInv_sub_X (k : ℕ) (i : σ) : 2 ≤ (iterInv a k i - X i).order := by
  cases k with
  | zero => simp
  | succ k =>
    rw [iterInv_succ, sub_sub_cancel_left, order_neg]
    exact (ha i).trans <|
      le_order_subst_left (hasSubst_iterInv ha k) (constantCoeff_iterInv ha k) _

/-- `MvPowerSeries.invSubst a` again has zero constant term and identity linear part, so it
satisfies the hypothesis on `a` itself. -/
theorem two_le_order_invSubst_sub_X (i : σ) : 2 ≤ (invSubst a i - X i).order := by
  rw [← sub_add_sub_cancel _ (iterInv a 2 i)]
  exact (le_min (le_order_invSubst_sub_iterInv ha 2 i)
    (two_le_order_iterInv_sub_X ha 2 i)).trans min_order_le_add

/-- **Two-sided**: `invSubst a` is also a left inverse of `a` (`invSubst a ∘ a = X`). -/
theorem subst_a_invSubst (i : σ) : subst a (invSubst a i) = X i := by
  have h1 : invSubst (invSubst a) = a :=
    leftInv_eq_rightInv (hasSubst_invSubst (two_le_order_invSubst_sub_X ha))
      (hasSubst_invSubst ha) (subst_invSubst ha) (subst_invSubst (two_le_order_invSubst_sub_X ha))
  have h2 := subst_invSubst (two_le_order_invSubst_sub_X ha) i
  rwa [h1] at h2

end CompositionalInverse

end Composition

/-! ### Torsion-freeness, base change, inverses, rescaling and renaming -/

section Map

variable {σ R S : Type*} [Semiring R] [Semiring S]

/-- Multivariate power series over `R` form a torsion-free `R`-module, coefficientwise. -/
instance instIsTorsionFree : Module.IsTorsionFree R (MvPowerSeries σ R) where
  isSMulRegular _ hr _ _ h := ext fun d ↦ hr.left (by simpa using congr(coeff d $h))

theorem map_injective (f : R →+* S) (hf : Function.Injective f) :
    Function.Injective (map (σ := σ) f) :=
  fun _ _ h ↦ ext fun d ↦ hf <| by rw [← coeff_map, ← coeff_map, h]

end Map

section Inverse

variable {σ τ R S : Type*} [Ring R] [Ring S]

/-- A ring homomorphism between power series rings carries the inverse of a series `D` with
constant coefficient `1` to the inverse of `φ D`, as soon as `φ D` has constant coefficient `1`
as well; `φ` need not preserve constant coefficients (it may be a substitution). -/
theorem map_invOfUnit_of_constantCoeff_eq_one {F : Type*}
    [FunLike F (MvPowerSeries σ R) (MvPowerSeries τ S)]
    [RingHomClass F (MvPowerSeries σ R) (MvPowerSeries τ S)] (φ : F) {D : MvPowerSeries σ R}
    (hD : constantCoeff D = 1) (hD' : constantCoeff (φ D) = 1) :
    φ (invOfUnit D 1) = invOfUnit (φ D) 1 :=
  left_inv_eq_right_inv (by rw [← map_mul, invOfUnit_mul D 1 hD, map_one])
    (mul_invOfUnit _ 1 hD')

end Inverse

section Rescale

variable {σ τ R S : Type*} [CommRing R]

theorem rescale_const_eq_subst (c : R) (f : MvPowerSeries σ R) :
    rescale (fun _ ↦ c) f = subst (fun s ↦ c • X s) f := by
  rw [rescale_eq_subst]; rfl

variable [CommRing S] [Algebra R S]

theorem subst_rescale {a : σ → MvPowerSeries τ S} (ha : HasSubst a) (c : σ → R)
    (f : MvPowerSeries σ R) :
    subst a (rescale c f) = subst (fun s ↦ c s • a s) f := by
  rw [rescale_eq_subst, subst_comp_subst_apply (HasSubst.smul_X c) ha]
  simp [subst_smul ha, subst_X ha]

theorem rescale_subst {a : σ → MvPowerSeries τ S} (ha : HasSubst a) (c : τ → S)
    (f : MvPowerSeries σ R) :
    rescale c (subst a f) = subst (fun s ↦ rescale c (a s)) f := by
  simp_rw [rescale_eq_subst, subst_comp_subst_apply ha (HasSubst.smul_X c)]

end Rescale

section Rename

variable {σ τ γ R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

theorem subst_rename (f : σ → τ) [Filter.TendstoCofinite f] {a : τ → MvPowerSeries γ S}
    (ha : HasSubst a) (p : MvPowerSeries σ R) :
    subst a (rename f p) = subst (a ∘ f) p := by
  rw [rename_eq_subst, subst_comp_subst_apply (HasSubst.X_comp f) ha]
  exact congr(subst $(funext fun s ↦ subst_X ha (f s)) p)

end Rename

end MvPowerSeries

end

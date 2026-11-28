/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
-- Vendored from the Chabauty project (`Chabauty/ForMathlib/MvPowerSeriesPDeriv.lean`).

module

public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.PiTopology
public import Mathlib.RingTheory.MvPowerSeries.Rename
public import Mathlib.RingTheory.MvPowerSeries.Substitution

/-!
# Formal partial derivatives of multivariate power series

Additions to Mathlib's `MvPowerSeries.pderiv`, the formal partial derivative with respect to
a variable. The chain rule for substitution (`MvPowerSeries.pderiv_subst`) is proved by
continuity and density from the polynomial case, which is the chain rule
`Derivation.map_mvPolynomial_aeval` for an arbitrary derivation: both sides are continuous for
the product topologies with *any* ring topology, so the proof instals the discrete topology and
the statement remains topology-free.

Also provides `MvPowerSeries.continuous_subst'`: substitution is continuous for the
product topologies, for any topologies on the coefficient rings for which `R` acts continuously
on `S` — each coefficient of `subst a f` is a fixed finite linear combination of coefficients
of `f`. (The prime distinguishes it from Mathlib's `MvPowerSeries.continuous_subst`, which
assumes discrete uniformities.) The coefficient lemma `MvPowerSeries.coeff_single_mul_X` reads
off the linear coefficients of a product `φ * X s`.
-/

@[expose] public section

open Filter Topology
open scoped MvPowerSeries.WithPiTopology

namespace Derivation

/-- The **chain rule** for a derivation applied to the evaluation of a multivariate polynomial;
`Derivation.map_aeval` is the case of one variable. -/
theorem map_mvPolynomial_aeval {R τ A M : Type*} [CommSemiring R] [Fintype τ] [CommSemiring A]
    [Algebra R A] [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M]
    (D : Derivation R A M) (f : τ → A) (p : MvPolynomial τ R) :
    D (MvPolynomial.aeval f p) =
      ∑ t, MvPolynomial.aeval f (MvPolynomial.pderiv t p) • D (f t) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq, add_smul, Finset.sum_add_distrib]
  | mul_X p i ih =>
    simp [leibniz, ih, MvPolynomial.pderiv_X, Pi.single_apply, add_smul,
      apply_ite (MvPolynomial.aeval f), Finset.sum_add_distrib, Finset.smul_sum, mul_smul, ite_smul]

end Derivation

namespace MvPowerSeries

theorem coeff_single_mul_X {σ R : Type*} [Semiring R] [DecidableEq σ] (φ : MvPowerSeries σ R)
    (s t : σ) : coeff (Finsupp.single t 1) (φ * X s) = if s = t then constantCoeff φ else 0 := by
  rw [X_def, coeff_mul_monomial]
  obtain rfl | h := eq_or_ne s t
  · simp
  · simp [Finsupp.single_le_iff, h]

variable {σ R : Type*} [CommRing R]

/-- The finiteness of `MvPowerSeries.coeff_subst_finite`, uniformly in the series substituted
into. -/
theorem hasFiniteSupport_coeff_prod_pow {τ : Type*} {a : τ → MvPowerSeries σ R}
    (ha : HasSubst a) (e : σ →₀ ℕ) :
    (fun d : τ →₀ ℕ ↦ coeff e (d.prod fun s i ↦ a s ^ i)).HasFiniteSupport := by
  convert coeff_subst_finite ha (fun _ ↦ 1 : MvPowerSeries τ R) e using 2
  exact (one_smul R _).symm

/-- Substitution of power series is continuous, coefficientwise: each coefficient of
`subst a f` is a fixed finite linear combination of coefficients of `f`.
This generalizes `MvPowerSeries.continuous_subst` from discrete uniformities to arbitrary
topologies on the coefficient rings, `R` acting continuously on `S`. -/
theorem continuous_subst' [TopologicalSpace R] {τ S : Type*} [CommRing S] [Algebra R S]
    [TopologicalSpace S] [ContinuousAdd S] [ContinuousSMul R S] {a : τ → MvPowerSeries σ S}
    (ha : HasSubst a) :
    Continuous (subst a : MvPowerSeries τ R → MvPowerSeries σ S) := by
  refine continuous_pi fun e ↦ ?_
  have hc := hasFiniteSupport_coeff_prod_pow ha e
  refine (continuous_finsetSum hc.toFinset fun d _ ↦
    (WithPiTopology.continuous_coeff R d).smul
      (continuous_const (y := coeff e (d.prod fun s i ↦ a s ^ i)))).congr fun f ↦ ?_
  refine ((coeff_subst ha f e).trans (finsum_eq_sum_of_support_subset _ ?_)).symm
  exact (Function.support_smul_subset_right (coeff · f) _).trans hc.coe_toFinset.ge

/-- Substitution along families with vanishing constant coefficients preserves the
constant coefficient. -/
theorem constantCoeff_subst_of_constantCoeff_zero {τ : Type*}
    {a : τ → MvPowerSeries σ R} (ha : HasSubst a)
    (ha' : ∀ s, constantCoeff (a s) = 0) (f : MvPowerSeries τ R) :
    constantCoeff (subst a f) = constantCoeff f := by
  classical
  rw [constantCoeff_subst ha, finsum_eq_single _ 0 ?_]
  · simp
  · intro d hd
    obtain ⟨s, hs⟩ := Finsupp.support_nonempty_iff.mpr hd
    rw [Finsupp.prod, map_prod, smul_eq_mul,
      Finset.prod_eq_zero hs (by
        rw [map_pow, ha' s, zero_pow (Nat.pos_of_ne_zero
          (Finsupp.mem_support_iff.mp hs)).ne']), mul_zero]

/-- `pderiv s` is continuous for the product topology: each coefficient of the derivative is
a fixed multiple of a single coefficient of the argument. This is what carries the calculus
from polynomials to power series by density. -/
theorem continuous_pderiv [TopologicalSpace R] [IsTopologicalSemiring R] (s : σ) :
    Continuous (pderiv s : MvPowerSeries σ R → MvPowerSeries σ R) := by
  refine continuous_pi fun d ↦ ?_
  change Continuous fun h : MvPowerSeries σ R ↦ coeff d (pderiv s h)
  simp only [coeff_pderiv]
  exact (WithPiTopology.continuous_coeff R _).mul continuous_const

/-- The chain rule for formal partial derivatives of a substitution. -/
theorem pderiv_subst {τ : Type*} [Fintype τ] {a : τ → MvPowerSeries σ R}
    (ha : HasSubst a) (s : σ) (f : MvPowerSeries τ R) :
    pderiv s (subst a f) = ∑ t : τ, subst a (pderiv t f) * pderiv s (a t) := by
  let : UniformSpace R := ⊥
  let : DiscreteTopology R := ⟨rfl⟩
  have key := MvPowerSeries.WithPiTopology.denseRange_toMvPowerSeries (σ := τ) (R := R)
  have h1 : Continuous fun f : MvPowerSeries τ R ↦ pderiv s (subst a f) :=
    (continuous_pderiv s).comp (continuous_subst' ha)
  have h2 : Continuous fun f : MvPowerSeries τ R ↦
      ∑ t : τ, subst a (pderiv t f) * pderiv s (a t) :=
    continuous_finsetSum _ fun t _ ↦
      ((continuous_subst' ha).comp (continuous_pderiv t)).mul_const _
  exact congr($(key.equalizer h1 h2 <| funext fun p ↦ by
    simp [subst_coe, pderiv_coe, Derivation.map_mvPolynomial_aeval]) f)

/-- The chain rule at the origin: for a substitution family with vanishing constant
coefficients, the constant coefficient of `∂ₛ (subst a f)` is `∑ₜ (∂ₜ f)(0) · (∂ₛ aₜ)(0)`. -/
theorem constantCoeff_pderiv_subst {τ : Type*} [Fintype τ] {a : τ → MvPowerSeries σ R}
    (ha : ∀ t, constantCoeff (a t) = 0) (s : σ) (f : MvPowerSeries τ R) :
    constantCoeff (pderiv s (subst a f)) =
      ∑ t, constantCoeff (pderiv t f) * constantCoeff (pderiv s (a t)) := by
  simp [pderiv_subst (hasSubst_of_constantCoeff_zero ha),
    constantCoeff_subst_of_constantCoeff_zero (hasSubst_of_constantCoeff_zero ha) ha]

/-- Formal partial derivatives commute. -/
theorem pderiv_comm (s t : σ) (h : MvPowerSeries σ R) :
    pderiv s (pderiv t h) = pderiv t (pderiv s h) := by
  ext d
  rw [coeff_pderiv, coeff_pderiv, coeff_pderiv, coeff_pderiv,
    add_right_comm d (Finsupp.single s 1) (Finsupp.single t 1)]
  rcases eq_or_ne s t with rfl | hst
  · ring
  · have h1 : (d + Finsupp.single s 1 : σ →₀ ℕ) t = d t := by
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm hst), add_zero]
    have h2 : (d + Finsupp.single t 1 : σ →₀ ℕ) s = d s := by
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hst, add_zero]
    rw [h1, h2]
    ring

/-- A substitution whose family is annihilated by `∂_s` is annihilated by `∂_s`. -/
theorem pderiv_subst_eq_zero {τ : Type*} [Finite τ] {a : τ → MvPowerSeries σ R}
    (ha : HasSubst a) (s : σ) (hz : ∀ t, pderiv s (a t) = 0) (f : MvPowerSeries τ R) :
    pderiv s (subst a f) = 0 := by
  cases nonempty_fintype τ
  rw [pderiv_subst ha]
  exact Finset.sum_eq_zero fun t _ ↦ by rw [hz t, mul_zero]

theorem coeff_X_mul_pderiv (s : σ) (f : MvPowerSeries σ R) (d : σ →₀ ℕ) :
    coeff d (X s * pderiv s f) = ((d s : ℕ) : R) * coeff d f := by
  classical
  rw [mul_comm, show (X s : MvPowerSeries σ R) = monomial (Finsupp.single s 1) 1 from rfl,
    coeff_mul_monomial]
  rcases eq_or_ne (d s) 0 with h0 | h0
  · rw [ite_eq_right fun hle ↦ by simpa [h0] using Finsupp.single_le_iff.mp hle, h0]
    simp
  · have hle : Finsupp.single s 1 ≤ d :=
      Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr h0)
    rw [ite_eq_left hle, mul_one, coeff_pderiv, tsub_add_cancel_of_le hle, Finsupp.tsub_apply,
      Finsupp.single_eq_same, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h0)]
    ring

/-- The Euler identity for formal power series: the operator `∑ s, X s * ∂/∂X s` acts on
the degree-`n` homogeneous part as multiplication by `n`. -/
theorem coeff_sum_X_mul_pderiv [Fintype σ] (f : MvPowerSeries σ R) (d : σ →₀ ℕ) :
    coeff d (∑ s, X s * pderiv s f) = ((d.degree : ℕ) : R) * coeff d f := by
  rw [map_sum, Finset.sum_congr rfl fun s _ ↦ coeff_X_mul_pderiv s f d, ← Finset.sum_mul,
    Finsupp.degree_eq_sum]
  push_cast
  rfl

theorem coeff_rename_equiv {τ : Type*} (e : σ ≃ τ) (f : MvPowerSeries σ R) (d : τ →₀ ℕ) :
    coeff d (rename (⇑e) f) = coeff (Finsupp.equivMapDomain e.symm d) f := by
  have hemb : Finsupp.embDomain e.toEmbedding = Finsupp.equivMapDomain (M := ℕ) e := by
    funext v
    rw [Finsupp.embDomain_eq_mapDomain, Finsupp.equivMapDomain_eq_mapDomain]
    rfl
  have hd : Finsupp.embDomain e.toEmbedding (Finsupp.equivMapDomain e.symm d) = d := by
    rw [hemb, ← Finsupp.equivMapDomain_trans, Equiv.symm_trans_self,
      Finsupp.equivMapDomain_refl]
  calc coeff d (rename (⇑e) f)
      = coeff (Finsupp.embDomain e.toEmbedding (Finsupp.equivMapDomain e.symm d))
          (rename (⇑e) f) := by rw [hd]
    _ = coeff (Finsupp.equivMapDomain e.symm d) f := coeff_embDomain_rename _ _ _

/-- Formal partial derivatives commute with variable renaming along an equivalence. -/
theorem rename_pderiv {τ : Type*} (e : σ ≃ τ) (s : σ) (f : MvPowerSeries σ R) :
    rename (⇑e) (pderiv s f) = pderiv (e s) (rename (⇑e) f) := by
  ext d
  rw [coeff_pderiv, coeff_rename_equiv, coeff_rename_equiv, coeff_pderiv]
  have h1 : Finsupp.equivMapDomain e.symm (d + Finsupp.single (e s) 1)
      = Finsupp.equivMapDomain e.symm d + Finsupp.single s 1 := by
    ext t
    classical
    simp [Finsupp.single_apply, e.injective.eq_iff]
  have h2 : Finsupp.equivMapDomain e.symm d s = d (e s) := by simp
  rw [h1, h2]

/-- Formal partial derivatives commute with a coefficient ring homomorphism. -/
theorem map_pderiv {S : Type*} [CommRing S] (f : R →+* S) (s : σ) (g : MvPowerSeries σ R) :
    map f (pderiv s g) = pderiv s (map f g) := by
  ext d
  rw [coeff_map, coeff_pderiv, coeff_pderiv, coeff_map, map_mul, map_add, map_natCast, map_one]

end MvPowerSeries

end

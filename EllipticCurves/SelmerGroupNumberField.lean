/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

public import EllipticCurves.Mathlib.AdicCompletionExtension
public import EllipticCurves.Mathlib.FormalGroup
public import EllipticCurves.SelmerGroup
public import EllipticCurves.WeierstrassFormalGroup.Filtration
public import Mathlib

/-!
# The 2-Selmer group of an elliptic curve over a number field

Let `E : y² = x³ + a₂x² + a₄x + a₆` be an elliptic curve over a number field `F` (with
`a₁ = a₃ = 0`), let `A = F[X]/(f)` be its étale algebra, and let
`W.selmerGroup₂ (𝓞 F) (fun v : InfinitePlace F ↦ v.Completion)` be its 2-Selmer group
(`WeierstrassCurve.Affine.selmerGroup₂`). This file cuts the 2-Selmer group out of a finite
group by the local conditions at finitely many places, so that it is finite and computable.

## Main statements

* `WeierstrassCurve.Affine.selmerGroup₂_le_selmerGroupA_inf_ker`: the 2-Selmer group is
  contained in the finite group `A(S,2) ⊓ ker N`, for `S` the set
  `WeierstrassCurve.Affine.discBadPrimes` of the places where `disc f` vanishes to order at least
  `2` or a coefficient has a pole.
* `WeierstrassCurve.Affine.selmerGroup₂_eq_badPrimes₂`: the 2-Selmer group is cut out of
  `A(S,2) ⊓ ker N` by the local conditions at the places of `WeierstrassCurve.Affine.badPrimes₂`
  (the places of `S` together with all even places) and at the infinite places. An even place
  with tame `disc f` imposes no unramifiedness constraint, but its local condition remains: the
  local image there exceeds the unramified classes with trivial norm by the factor
  `(#𝔽_v)^(v(2))` of the counting formula.
* `WeierstrassCurve.Affine.finite_selmerGroup₂`: the 2-Selmer group is finite.
* `WeierstrassCurve.Affine.range_μ_le_selmerGroupA_empty_of_exp_neg_one_le_discr`: at a finite
  place with integral coefficients and `v(disc f) ≥ exp (-1)`, the local descent image consists
  of unramified classes — with no condition at `2`. Such places are "effectively good" for the
  2-Selmer group: their local conditions beyond unramifiedness are subsumed (up to the norm and
  counting steps) by those of good places.
* `WeierstrassCurve.Affine.selmerGroupA_inf_ker_normM_eq_range_μ`: at such a place of odd residue
  characteristic, the image of `μ_v` is exactly the group of unramified classes with trivial
  norm; this is proved by counting.
* `WeierstrassCurve.Affine.card_range_μ_adicCompletion`: the size of the local image at a finite
  place is `#E(F_v)[2] · (#𝔽_v)^(v(2))`, so `#E(F_v)[2]` when the residue characteristic is odd.
  It rests on the formal-group structure theorem: a finite-index subgroup of `E(F_v)` is
  isomorphic to `(𝒪_v, +)`, by `EllipticCurves.WeierstrassFormalGroup.Filtration`.
* `WeierstrassCurve.Affine.two_mul_card_selmerGroup₂_le`: if
  `WeierstrassCurve.Affine.discBadPrimes` is empty, the class groups of the field factors of `A`
  are trivial and `-1` is not a square in `F`, then twice the order of the 2-Selmer group is at
  most the product of `2 ^ (rank + 1)` over the factors.

Both directions of the semilocal comparison of global and local unramifiedness
(`WeierstrassCurve.Affine.localRes_mem_selmerGroupA`,
`WeierstrassCurve.Affine.mem_selmerGroupA_of_forall_localRes`) are proved, via contraction of
primes along the embeddings of the field factors and their completions.
-/

@[expose] public section

open Polynomial IsDedekindDomain

namespace WeierstrassCurve.Affine

variable {K : Type*} [Field K] (W : Affine K)

section WithZeroArith

/- Private helpers for the norm-parity argument at places with `v(disc f) = exp (-1)`:
arithmetic in the value group `ℤᵐ⁰`, extraction of the unique critical index from a weighted
product of integral values equal to `exp (-1)`, and parity of the critical component of a
weighted product that is a square. -/

open WithZero

private lemma eq_exp_neg_one_or_eq_one {t : ℤᵐ⁰} (h1 : exp (-1) ≤ t) (h2 : t ≤ 1) :
    t = exp (-1) ∨ t = 1 := by
  have ht0 : t ≠ 0 := fun h0 ↦ by simp [h0] at h1
  rw [← exp_log ht0] at h1 h2 ⊢
  rw [← exp_zero] at h2
  rw [exp_le_exp] at h1 h2
  simp only [exp_inj, exp_eq_one]
  lia

private lemma exp_sum {ι : Type*} (s : Finset ι) (g : ι → ℤ) :
    exp (∑ q ∈ s, g q) = ∏ q ∈ s, exp (g q) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.prod_cons, exp_add, ih]

private lemma sum_mul_log_eq {ι : Type*} [Fintype ι] {t : ι → ℤᵐ⁰} (ht : ∀ q, t q ≠ 0)
    (e : ι → ℕ) {c : ℤᵐ⁰} (hprod : ∏ q, t q ^ e q = c) :
    ∑ q, (e q : ℤ) * log (t q) = log c := by
  have h : ∏ q, t q ^ e q = exp (∑ q, (e q : ℤ) * log (t q)) := by
    rw [exp_sum]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    rw [show ((e q : ℤ) * log (t q)) = e q • log (t q) by rw [nsmul_eq_mul], exp_nsmul,
      exp_log (ht q)]
  rw [← hprod, h, log_exp]

theorem _root_.Finset.exists_eq_one_of_sum_eq_one {ι : Type*} {s : Finset ι} {f : ι → ℤ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (h : ∑ i ∈ s, f i = 1) :
    ∃ i ∈ s, f i = 1 ∧ ∀ j ∈ s, j ≠ i → f j = 0 := by
  obtain ⟨i, hi, hfi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h ▸ one_ne_zero)
  refine ⟨i, hi, by lia [Finset.single_le_sum hf hi, hf i hi], fun j hj hji ↦ ?_⟩
  lia [Finset.add_le_sum hf hi hj hji.symm, hf j hj, hf i hi]

private lemma exists_unique_neg_one_of_sum {ι : Type*} [Fintype ι] {e : ι → ℕ} {l : ι → ℤ}
    (hl : ∀ q, l q ≤ 0) (he : ∀ q, 1 ≤ e q) (hsum : ∑ q, (e q : ℤ) * l q = -1) :
    ∃ q₀, e q₀ = 1 ∧ l q₀ = -1 ∧ ∀ q ≠ q₀, l q = 0 := by
  obtain ⟨q₀, -, h₀, h⟩ := Finset.exists_eq_one_of_sum_eq_one (s := .univ)
    (f := fun q ↦ (e q : ℤ) * -l q) (fun q _ ↦ mul_nonneg (Int.natCast_nonneg _)
      (neg_nonneg.mpr (hl q))) (by simp [hsum])
  have he₀ : (e q₀ : ℤ) = 1 := Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg _) h₀
  rw [he₀, one_mul] at h₀
  exact ⟨q₀, mod_cast he₀, by lia, fun q hq ↦ by
    simpa [Nat.one_le_iff_ne_zero.mp (he q)] using h q (Finset.mem_univ q) hq⟩

private lemma even_log_of_prod_eq_sq {ι : Type*} [Fintype ι] {t : ι → ℤᵐ⁰} {e : ι → ℕ}
    {s : ℤᵐ⁰} (ht : ∀ q, t q ≠ 0) {q₀ : ι} (he : e q₀ = 1)
    (hev : ∀ q ≠ q₀, (2 : ℤ) ∣ log (t q)) (hprod : ∏ q, t q ^ e q = s ^ 2) :
    (2 : ℤ) ∣ log (t q₀) := by
  classical
  have hsum := sum_mul_log_eq ht e hprod
  rw [log_pow, nsmul_eq_mul, Nat.cast_ofNat] at hsum
  rw [← Finset.add_sum_erase _ (fun q ↦ (e q : ℤ) * log (t q)) (Finset.mem_univ q₀), he]
    at hsum
  have hdvd : (2 : ℤ) ∣ ∑ q ∈ Finset.univ.erase q₀, (e q : ℤ) * log (t q) :=
    Finset.dvd_sum fun q hq ↦ ((hev q (Finset.mem_erase.mp hq).1).mul_left _)
  obtain ⟨c, hc⟩ := hdvd
  exact ⟨log s - c, by push_cast at hsum ⊢; lia⟩

end WithZeroArith

-- Degree counting for the squarefree cubic: `2 ^ (g - 1) ≤ r + 1` for `g` factors, `r` of them
-- linear — the pointwise bound `2 ≤ deg q + [deg q = 1]` sums to `2g ≤ 3 + r`, and `g ≤ 3`.
private lemma two_pow_le_card_linear_factors :
    2 ^ (Nat.card W.f.Factors - 1) ≤
      Nat.card {q : W.f.Factors // (q : K[X]).natDegree = 1} + 1 := by
  have := Polynomial.Factors.finite W.f_ne_zero
  have := Fintype.ofFinite W.f.Factors
  have key (g r : ℕ) (hg : g ≤ 3) (h2g : 2 * g ≤ 3 + r) : 2 ^ (g - 1) ≤ r + 1 := by
    interval_cases g <;> lia
  have hdeg : ∑ q : W.f.Factors, (q : K[X]).natDegree ≤ 3 :=
    W.natDegree_f ▸ Polynomial.Factors.sum_natDegree_le W.f_ne_zero
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype (fun q : W.f.Factors ↦ (q : K[X]).natDegree = 1)]
  refine key _ _ ?_ ?_
  · rw [← Finset.card_univ, Finset.card_eq_sum_ones]
    exact (Finset.sum_le_sum fun q _ ↦ q.irreducible.natDegree_pos).trans hdeg
  · calc 2 * Fintype.card W.f.Factors
        = ∑ _q : W.f.Factors, 2 := by simp [mul_comm]
      _ ≤ ∑ q : W.f.Factors,
            ((q : K[X]).natDegree + if (q : K[X]).natDegree = 1 then 1 else 0) :=
        Finset.sum_le_sum fun q _ ↦ by have := q.irreducible.natDegree_pos; grind
      _ = (∑ q : W.f.Factors, (q : K[X]).natDegree) +
            (Finset.univ.filter fun q : W.f.Factors ↦ (q : K[X]).natDegree = 1).card := by
        rw [Finset.sum_add_distrib, Finset.card_filter]
      _ ≤ 3 + _ := Nat.add_le_add_right hdeg _

/-!
### Reduction to the bad places, and finiteness

Over a number field, the local condition at a *good* finite place `v` (odd residue
characteristic, good reduction — both guaranteed by `v ∉ W.badPrimes (𝓞 F)`) is implied by
`v`-unramifiedness together with the norm condition: the image of the local descent map is
exactly the subgroup of unramified classes in the kernel of the local norm. Consequently the
2-Selmer group equals the subgroup of the *finite* group `A(S,2) ⊓ ker N` cut out by the local
conditions at the bad and infinite places, which makes it computable and in particular finite.
-/

section NumberField

open NumberField

variable {F : Type*} [Field F] [NumberField F] (W : Affine F)

/- Local notation: `F_[v]` and `𝒪_[v]` are the completion of `F` at the finite place `v` and
its valuation ring, `𝕎[v]` is the base change of `W` to `F_[v]` (as an affine curve), and
`𝕃 p` is the field factor `F[X]/(p)` of the étale algebra attached to a factor `p` of `f`. -/
local notation:max "F_[" v "]" => HeightOneSpectrum.adicCompletion F v
local notation:max "𝒪_[" v "]" => HeightOneSpectrum.adicCompletionIntegers F v
local notation:max "𝕎[" v "]" =>
  WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))
local notation:max "𝕃" p:max => AdjoinRoot (p : F[X])

/-!
The passage between the global and the local conditions relates unramifiedness of a square
class `m` of the étale algebra `A = F[X]/(f)` at the primes of the field factors of `A` above
a finite place `v` to unramifiedness of the localization of `m` over the valuation ring of
`F_v`. Here "unramified over the valuation ring" is expressed by `selmerGroupA 𝒪_[v] ∅` of
the base-changed curve — the subgroup of square classes with even valuations at all primes
of the rings of integers of the local field factors.

Both directions are proved. Global to local (`localRes_mem_selmerGroupA`): every monic
irreducible factor `q` of `f` over `F_v` divides the image of a unique factor `p` of `f`
over `F`, the induced embedding `F[X]/(p) → F_v[X]/(q)` contracts the prime of the local
ring of integers to a prime `w ∣ v` of the ring of integers of `F[X]/(p)`, and valuations
transform by the ramification index along this embedding, which preserves evenness.

Local to global (`mem_selmerGroupA_of_forall_localRes`): conversely, every prime `w ∣ v`
of a field factor `F[X]/(p)` arises from a local factor `q`, namely the minimal polynomial
over `F_v` of the image of the root in the completion of `F[X]/(p)` at `w`
(`localFactor`). The embedding `F_v[X]/(q) → (F[X]/(p))_w` transports evenness of the
valuation from the primes of the local ring of integers to the valuation of the completion,
which restricts to the `w`-adic valuation. This uses the extension `F_v →+* (F[X]/(p))_w` of
adic completions from `EllipticCurves.Mathlib.AdicCompletionExtension` (adapted from the FLT
project) — but not the full decomposition `A ⊗ F_v ≅ ∏ (L_p)_w` of the completed étale
algebra: for parity of valuations, ramification is harmless in both directions.

The remaining local statement — at an effectively good place (odd residue characteristic,
integral coefficients, `v(disc f) ≥ exp (-1)`, so in particular at every good place), the
image of `μ_v` is exactly the group of unramified square classes with trivial norm
(`selmerGroupA_inf_ker_normM_eq_range_μ`) — is proved by counting both sides against
`#E(F_v)[2]`. All in all, the reduction of the 2-Selmer group to the bad places is fully
proved.
-/

section Semilocal

open AdjoinRoot IsDedekindDomain.HeightOneSpectrum

variable (v : HeightOneSpectrum (𝓞 F))

-- The instance found by unifying through the `ringOfIntegersFactor` abbreviation carries
-- mismatched `SMul` arguments; pin them to the `Algebra`-derived ones.
private instance instIsScalarTowerRingOfIntegersFactor (p : W.f.Factors) :
    @IsScalarTower (𝓞 F) (W.ringOfIntegersFactor (𝓞 F) p) (𝕃 p)
      Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
  .of_algebraMap_eq' rfl

-- The base-change map on a field factor is integral on the ring of integers.
private lemma isIntegral_mapOfDvd {p : W.f.Factors} {q : 𝕎[v].f.Factors}
    (hq : (q : F_[v][X]) ∣ (p : F[X]).map (algebraMap F F_[v]))
    (x : W.ringOfIntegersFactor (𝓞 F) p) :
    _root_.IsIntegral 𝒪_[v] (AdjoinRoot.map (algebraMap F F_[v]) _ _ hq (x : 𝕃 p)) := by
  obtain ⟨P, hPm, hPe⟩ := x.prop
  refine ⟨P.map (algebraMap (𝓞 F) 𝒪_[v]), hPm.map _, ?_⟩
  have h2 := congr(AdjoinRoot.map (algebraMap F F_[v]) _ _ hq $hPe)
  rw [map_zero, Polynomial.hom_eval₂] at h2
  rw [Polynomial.eval₂_map]
  exact congr(Polynomial.eval₂ $(map_comp_algebraMap v hq)
    (AdjoinRoot.map (algebraMap F F_[v]) _ _ hq (x : 𝕃 p)) P).symm.trans h2

-- The base-change map on the rings of integers of the field factors: the restriction of
-- `AdjoinRoot.map` to the integral closures.
private noncomputable def integerMapOfDvd {p : W.f.Factors} {q : 𝕎[v].f.Factors}
    (hq : (q : F_[v][X]) ∣ (p : F[X]).map (algebraMap F F_[v])) :
    W.ringOfIntegersFactor (𝓞 F) p →+* 𝕎[v].ringOfIntegersFactor 𝒪_[v] q :=
  ((AdjoinRoot.map (algebraMap F F_[v]) _ _ hq).comp
    (algebraMap (W.ringOfIntegersFactor (𝓞 F) p) (𝕃 p))).codRestrict
      (integralClosure 𝒪_[v] (AdjoinRoot (q : F_[v][X]))).toSubring
      fun x ↦ W.isIntegral_mapOfDvd v hq x

-- The square of ring homomorphisms defining `integerMapOfDvd`.
private lemma algebraMap_comp_integerMapOfDvd {p : W.f.Factors} {q : 𝕎[v].f.Factors}
    (hq : (q : F_[v][X]) ∣ (p : F[X]).map (algebraMap F F_[v])) :
    (algebraMap (𝕎[v].ringOfIntegersFactor 𝒪_[v] q) (AdjoinRoot (q : F_[v][X]))).comp
        (W.integerMapOfDvd v hq) =
      (AdjoinRoot.map (algebraMap F F_[v]) _ _ hq).comp
        (algebraMap (W.ringOfIntegersFactor (𝓞 F) p) (𝕃 p)) :=
  RingHom.ext fun _ ↦ rfl

-- The square `𝓞 F → 𝒪_v → B_q` versus `𝓞 F → B_p → B_q` on the rings of integers.
private lemma integerMapOfDvd_comp_algebraMap {p : W.f.Factors} {q : 𝕎[v].f.Factors}
    (hq : (q : F_[v][X]) ∣ (p : F[X]).map (algebraMap F F_[v])) :
    (W.integerMapOfDvd v hq).comp (algebraMap (𝓞 F) (W.ringOfIntegersFactor (𝓞 F) p)) =
      (algebraMap 𝒪_[v] (𝕎[v].ringOfIntegersFactor 𝒪_[v] q)).comp
        (algebraMap (𝓞 F) 𝒪_[v]) := by
  ext c
  exact RingHom.congr_fun (map_comp_algebraMap v hq) c

-- The double contraction of a prime of the local ring of integers is `v`.
private lemma comap_comap_integerMapOfDvd {p : W.f.Factors} {q : 𝕎[v].f.Factors}
    (hq : (q : F_[v][X]) ∣ (p : F[X]).map (algebraMap F F_[v]))
    (w : HeightOneSpectrum (𝕎[v].ringOfIntegersFactor 𝒪_[v] q)) :
    (w.asIdeal.comap (W.integerMapOfDvd v hq)).comap
      (algebraMap (𝓞 F) (W.ringOfIntegersFactor (𝓞 F) p)) = v.asIdeal := by
  rw [Ideal.comap_comap, integerMapOfDvd_comp_algebraMap W v hq, ← Ideal.comap_comap]
  have h1 : w.asIdeal.comap (algebraMap 𝒪_[v] (𝕎[v].ringOfIntegersFactor 𝒪_[v] q)) =
      IsLocalRing.maximalIdeal 𝒪_[v] :=
    IsLocalRing.eq_maximalIdeal (w.under 𝒪_[v]).isMaximal
  rw [h1, HeightOneSpectrum.comap_maximalIdeal_adicCompletionIntegers]

-- The contraction of a prime of the local ring of integers to the global one is nonzero.
private lemma comap_integerMapOfDvd_ne_bot {p : W.f.Factors} {q : 𝕎[v].f.Factors}
    (hq : (q : F_[v][X]) ∣ (p : F[X]).map (algebraMap F F_[v]))
    (w : HeightOneSpectrum (𝕎[v].ringOfIntegersFactor 𝒪_[v] q)) :
    w.asIdeal.comap (W.integerMapOfDvd v hq) ≠ ⊥ := by
  refine Ideal.comap_ne_bot_of_comap_comap_ne_bot (FaithfulSMul.algebraMap_injective (𝓞 F)
    (W.ringOfIntegersFactor (𝓞 F) p)) ?_
  rw [W.comap_comap_integerMapOfDvd v hq w]
  exact v.ne_bot

-- The contracted prime lies over `v`.
private lemma under_comapOfNeBot_integerMapOfDvd {p : W.f.Factors} {q : 𝕎[v].f.Factors}
    (hq : (q : F_[v][X]) ∣ (p : F[X]).map (algebraMap F F_[v]))
    (w : HeightOneSpectrum (𝕎[v].ringOfIntegersFactor 𝒪_[v] q)) :
    (HeightOneSpectrum.comapOfNeBot (W.integerMapOfDvd v hq) w
      (W.comap_integerMapOfDvd_ne_bot v hq w)).under (𝓞 F) = v :=
  HeightOneSpectrum.ext (W.comap_comap_integerMapOfDvd v hq w)

variable [W.IsElliptic] [W.IsCharNeTwoNF]

/- The `F_v`-algebra structure on the completion of the field factor `F[X]/(p)` at a place
`w` above `v`, via `adicCompletionExtension`; a local instance for the constructions below. -/
@[implicit_reducible]
private noncomputable def algebraAdicCompletionFactor (p : W.f.Factors)
    (w : HeightOneSpectrum (W.ringOfIntegersFactor (𝓞 F) p)) [w.asIdeal.LiesOver v.asIdeal] :
    Algebra F_[v] (w.adicCompletion (𝕃 p)) :=
  (adicCompletionExtension F (𝕃 p) v w).toAlgebra

attribute [local instance] algebraAdicCompletionFactor

-- The square `F → F_v → (F[X]/(p))_w` = `F → F[X]/(p) → (F[X]/(p))_w` of coefficient maps.
private lemma algebraMap_adicCompletion_comp (p : W.f.Factors)
    (w : HeightOneSpectrum (W.ringOfIntegersFactor (𝓞 F) p)) [w.asIdeal.LiesOver v.asIdeal] :
    (algebraMap F_[v] (w.adicCompletion (𝕃 p))).comp (algebraMap F F_[v]) =
      (algebraMap (𝕃 p) (w.adicCompletion (𝕃 p))).comp (algebraMap F (𝕃 p)) := by
  refine RingHom.ext fun c ↦ ?_
  exact adicCompletionExtension_coe F (𝕃 p) v w c

-- Evaluating a base-changed polynomial at the image of the root in the completion.
private lemma aeval_root_adicCompletion (p : W.f.Factors)
    (w : HeightOneSpectrum (W.ringOfIntegersFactor (𝓞 F) p)) [w.asIdeal.LiesOver v.asIdeal]
    (g : F[X]) :
    Polynomial.aeval (algebraMap (𝕃 p) (w.adicCompletion (𝕃 p)) (root (p : F[X])))
        (g.map (algebraMap F F_[v])) =
      algebraMap (𝕃 p) (w.adicCompletion (𝕃 p)) (AdjoinRoot.mk (p : F[X]) g) := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← aeval_eq, Polynomial.aeval_def,
    Polynomial.hom_eval₂]
  exact congr(Polynomial.eval₂ $(W.algebraMap_adicCompletion_comp v p w)
    (algebraMap (𝕃 p) (w.adicCompletion (𝕃 p)) (root (p : F[X]))) g)

-- The image of the root in the completion is integral over `F_v`.
private lemma isIntegral_root_adicCompletion (p : W.f.Factors)
    (w : HeightOneSpectrum (W.ringOfIntegersFactor (𝓞 F) p)) [w.asIdeal.LiesOver v.asIdeal] :
    _root_.IsIntegral F_[v]
      (algebraMap (𝕃 p) (w.adicCompletion (𝕃 p)) (root (p : F[X]))) := by
  refine ⟨(p : F[X]).map (algebraMap F F_[v]), p.monic.map _, ?_⟩
  rw [← Polynomial.aeval_def, W.aeval_root_adicCompletion v p w, AdjoinRoot.mk_self, map_zero]

/- The local factor of `f` attached to a place `w` of the field factor `F[X]/(p)` above `v`:
the minimal polynomial over `F_v` of the image of the root in the completion at `w`. -/
private noncomputable def localFactor (p : W.f.Factors)
    (w : HeightOneSpectrum (W.ringOfIntegersFactor (𝓞 F) p)) [w.asIdeal.LiesOver v.asIdeal] :
    𝕎[v].f.Factors :=
  ⟨minpoly F_[v] (algebraMap (𝕃 p) (w.adicCompletion (𝕃 p)) (root (p : F[X]))),
    minpoly.monic (W.isIntegral_root_adicCompletion v p w),
    minpoly.irreducible (W.isIntegral_root_adicCompletion v p w), by
      rw [baseChange_f]
      refine minpoly.dvd _ _ ?_
      rw [W.aeval_root_adicCompletion v p w, AdjoinRoot.mk_eq_zero.mpr p.dvd, map_zero]⟩

private lemma coe_localFactor (p : W.f.Factors)
    (w : HeightOneSpectrum (W.ringOfIntegersFactor (𝓞 F) p)) [w.asIdeal.LiesOver v.asIdeal] :
    (W.localFactor v p w : F_[v][X]) =
      minpoly F_[v] (algebraMap (𝕃 p)
        (w.adicCompletion (𝕃 p)) (root (p : F[X]))) :=
  rfl

/- The embedding of the local field factor into the completion, sending the root of the
local factor to the image of the global root. -/
private noncomputable def localFactorEmb (p : W.f.Factors)
    (w : HeightOneSpectrum (W.ringOfIntegersFactor (𝓞 F) p)) [w.asIdeal.LiesOver v.asIdeal] :
    AdjoinRoot (W.localFactor v p w : F_[v][X]) →+*
      w.adicCompletion (𝕃 p) :=
  AdjoinRoot.lift (algebraMap F_[v] (w.adicCompletion (𝕃 p)))
    (algebraMap (𝕃 p) (w.adicCompletion (𝕃 p)) (root (p : F[X]))) (by
      rw [W.coe_localFactor v p w]
      exact minpoly.aeval _ _)

private lemma localFactorEmb_of (p : W.f.Factors)
    (w : HeightOneSpectrum (W.ringOfIntegersFactor (𝓞 F) p)) [w.asIdeal.LiesOver v.asIdeal]
    (c : F_[v]) :
    W.localFactorEmb v p w (AdjoinRoot.of _ c) =
      algebraMap F_[v] (w.adicCompletion (𝕃 p)) c :=
  AdjoinRoot.lift_of _

-- The square `𝒪_v → F_v[X]/(q) → (F[X]/(p))_w` = `𝒪_v → 𝒪_w → (F[X]/(p))_w`.
private lemma localFactorEmb_comp_algebraMap (p : W.f.Factors)
    (w : HeightOneSpectrum (W.ringOfIntegersFactor (𝓞 F) p)) [w.asIdeal.LiesOver v.asIdeal] :
    (W.localFactorEmb v p w).comp
        (algebraMap 𝒪_[v] (AdjoinRoot (W.localFactor v p w : F_[v][X]))) =
      (algebraMap (w.adicCompletionIntegers (𝕃 p)) (w.adicCompletion (𝕃 p))).comp
        (adicCompletionIntegersExtension F (𝕃 p) v w) := by
  ext c
  rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply 𝒪_[v] F_[v]
      (AdjoinRoot (W.localFactor v p w : F_[v][X])),
    AdjoinRoot.algebraMap_eq, W.localFactorEmb_of v p w]
  rfl

-- The embedding maps the local ring of integers into the integers of the completion.
private lemma localFactorEmb_mem_adicCompletionIntegers (p : W.f.Factors)
    (w : HeightOneSpectrum (W.ringOfIntegersFactor (𝓞 F) p)) [w.asIdeal.LiesOver v.asIdeal]
    (x : 𝕎[v].ringOfIntegersFactor 𝒪_[v] (W.localFactor v p w)) :
    W.localFactorEmb v p w (x : AdjoinRoot (W.localFactor v p w : F_[v][X])) ∈
      w.adicCompletionIntegers (𝕃 p) := by
  obtain ⟨P, hPm, hPe⟩ := x.prop
  have h2 := congr(W.localFactorEmb v p w $hPe)
  rw [map_zero, Polynomial.hom_eval₂, W.localFactorEmb_comp_algebraMap v p w] at h2
  have hint2 : _root_.IsIntegral (w.adicCompletionIntegers (𝕃 p))
      (W.localFactorEmb v p w (x : AdjoinRoot (W.localFactor v p w : F_[v][X]))) := by
    refine ⟨P.map (adicCompletionIntegersExtension F (𝕃 p) v w), hPm.map _, ?_⟩
    rwa [Polynomial.eval₂_map]
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint2
  rw [← hy]
  exact y.prop

/- The restriction of `localFactorEmb` to the rings of integers. -/
private noncomputable def localFactorIntegerEmb (p : W.f.Factors)
    (w : HeightOneSpectrum (W.ringOfIntegersFactor (𝓞 F) p)) [w.asIdeal.LiesOver v.asIdeal] :
    𝕎[v].ringOfIntegersFactor 𝒪_[v] (W.localFactor v p w) →+*
      w.adicCompletionIntegers (𝕃 p) :=
  ((W.localFactorEmb v p w).comp (algebraMap _ _)).codRestrict
    (w.adicCompletionIntegers (𝕃 p)).toSubring
    fun x ↦ W.localFactorEmb_mem_adicCompletionIntegers v p w x

private lemma algebraMap_comp_localFactorIntegerEmb (p : W.f.Factors)
    (w : HeightOneSpectrum (W.ringOfIntegersFactor (𝓞 F) p)) [w.asIdeal.LiesOver v.asIdeal] :
    (algebraMap (w.adicCompletionIntegers (𝕃 p))
        (w.adicCompletion (𝕃 p))).comp (W.localFactorIntegerEmb v p w) =
      (W.localFactorEmb v p w).comp (algebraMap _ _) :=
  RingHom.ext fun _ ↦ rfl

-- The contraction of the maximal ideal of `𝒪_w` to the local ring of integers is nonzero.
private lemma comap_localFactorIntegerEmb_ne_bot (p : W.f.Factors)
    (w : HeightOneSpectrum (W.ringOfIntegersFactor (𝓞 F) p)) [w.asIdeal.LiesOver v.asIdeal] :
    (IsDiscreteValuationRing.maximalIdeal (w.adicCompletionIntegers (𝕃 p))).asIdeal.comap
      (W.localFactorIntegerEmb v p w) ≠ ⊥ := by
  refine Ideal.comap_ne_bot_of_comap_comap_ne_bot (FaithfulSMul.algebraMap_injective 𝒪_[v]
    (𝕎[v].ringOfIntegersFactor 𝒪_[v] (W.localFactor v p w))) ?_
  have hsq0 : (W.localFactorIntegerEmb v p w).comp
      (algebraMap 𝒪_[v] (𝕎[v].ringOfIntegersFactor 𝒪_[v] (W.localFactor v p w))) =
      adicCompletionIntegersExtension F (𝕃 p) v w := by
    ext c : 2
    exact RingHom.congr_fun (W.localFactorEmb_comp_algebraMap v p w) c
  rw [Ideal.comap_comap, hsq0, IsDiscreteValuationRing.asIdeal_maximalIdeal,
    comap_maximalIdeal_adicCompletionIntegersExtension]
  exact IsDiscreteValuationRing.not_a_field _

-- The embedding of the local field factor is compatible with the CRT projections.
private lemma localFactorEmb_projFactor (p : W.f.Factors)
    (w : HeightOneSpectrum (W.ringOfIntegersFactor (𝓞 F) p)) [w.asIdeal.LiesOver v.asIdeal]
    (a : W.A) :
    W.localFactorEmb v p w (projFactor 𝕎[v].f_ne_zero 𝕎[v].squarefree_f
        (W.localFactor v p w) (W.mapA F_[v] a)) =
      algebraMap (𝕃 p) (w.adicCompletion (𝕃 p))
        (projFactor W.f_ne_zero W.squarefree_f p a) := by
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective a
  rw [mapA_mk, projFactor_mk, projFactor_mk, localFactorEmb, AdjoinRoot.lift_mk]
  exact W.aeval_root_adicCompletion v p w g

-- Unfolding of the local unramifiedness condition into per-factor divisibilities.
private lemma localRes_mem_selmerGroupA_iff (S : Set (HeightOneSpectrum 𝒪_[v])) (a : W.Aˣ) :
    W.localRes F_[v] (QuotientGroup.mk a) ∈ 𝕎[v].selmerGroupA 𝒪_[v] S ↔
    ∀ (q : 𝕎[v].f.Factors)
      (w' : HeightOneSpectrum (𝕎[v].ringOfIntegersFactor 𝒪_[v] q)),
      w' ∉ HeightOneSpectrum.primesAbove 𝒪_[v] (𝕎[v].ringOfIntegersFactor 𝒪_[v] q) S →
      (2 : ℤ) ∣ Multiplicative.toAdd (w'.valuationOfNeZero
        (Units.map (projFactor 𝕎[v].f_ne_zero 𝕎[v].squarefree_f q).toMonoidHom
          (Units.map (W.mapA F_[v]).toMonoidHom a))) := by
  rw [localRes_mk]
  exact 𝕎[v].mem_selmerGroupA_unit_iff 𝒪_[v] S _

-- Transport of the divisibility from the contracted prime of the local factor to `w`.
private lemma dvd_toAdd_valuationOfNeZero_of_localFactor (p : W.f.Factors)
    (w : HeightOneSpectrum (W.ringOfIntegersFactor (𝓞 F) p)) [w.asIdeal.LiesOver v.asIdeal]
    (a : W.Aˣ)
    (h : (2 : ℤ) ∣ Multiplicative.toAdd ((HeightOneSpectrum.comapOfNeBot
        (W.localFactorIntegerEmb v p w) (IsDiscreteValuationRing.maximalIdeal _)
        (W.comap_localFactorIntegerEmb_ne_bot v p w)).valuationOfNeZero
      (Units.map (projFactor 𝕎[v].f_ne_zero 𝕎[v].squarefree_f
        (W.localFactor v p w)).toMonoidHom
        (Units.map (W.mapA F_[v]).toMonoidHom a)))) :
    (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero
      (Units.map (projFactor W.f_ne_zero W.squarefree_f p).toMonoidHom a)) := by
  have hkey := HeightOneSpectrum.dvd_toAdd_valuationOfNeZero_map
    (W.localFactorEmb v p w) (W.localFactorIntegerEmb v p w)
    (W.algebraMap_comp_localFactorIntegerEmb v p w)
    (IsDiscreteValuationRing.maximalIdeal _)
    (W.comap_localFactorIntegerEmb_ne_bot v p w) _ h
  have hunits : Units.map (W.localFactorEmb v p w : _ →* _)
      (Units.map (projFactor 𝕎[v].f_ne_zero 𝕎[v].squarefree_f
        (W.localFactor v p w)).toMonoidHom
        (Units.map (W.mapA F_[v]).toMonoidHom a)) =
      Units.map (algebraMap (𝕃 p) (w.adicCompletion (𝕃 p))).toMonoidHom
        (Units.map (projFactor W.f_ne_zero W.squarefree_f p).toMonoidHom a) :=
    Units.ext (W.localFactorEmb_projFactor v p w (a : W.A))
  rwa [hunits, HeightOneSpectrum.valuationOfNeZero_maximalIdeal_adicCompletionIntegers] at hkey

-- The base-change maps of the field factors are compatible with the CRT projections.
private lemma map_projFactor {p : W.f.Factors} {q : 𝕎[v].f.Factors}
    (hq : (q : F_[v][X]) ∣ (p : F[X]).map (algebraMap F F_[v])) (a : W.A) :
    AdjoinRoot.map (algebraMap F F_[v]) _ _ hq (projFactor W.f_ne_zero W.squarefree_f p a) =
      projFactor 𝕎[v].f_ne_zero 𝕎[v].squarefree_f q (W.mapA F_[v] a) := by
  obtain ⟨g, rfl⟩ := mk_surjective a
  rw [projFactor_mk, AdjoinRoot.map_mk, mapA_mk, projFactor_mk]

end Semilocal

-- The inertia degree of a factor prime is positive.
private lemma one_le_inertiaDeg (v : HeightOneSpectrum (𝓞 F)) (q : 𝕎[v].f.Factors)
    (w : HeightOneSpectrum (𝕎[v].ringOfIntegersFactor 𝒪_[v] q)) :
    1 ≤ w.asIdeal.inertiaDeg 𝒪_[v] := by
  have hFD : FiniteDimensional F_[v] (AdjoinRoot (q : F_[v][X])) :=
    (AdjoinRoot.powerBasis' q.monic).finite
  have : Algebra.IsAlgebraic F_[v] (AdjoinRoot (q : F_[v][X])) := .of_finite ..
  have : CharZero F_[v] :=
    charZero_of_injective_algebraMap (algebraMap F F_[v]).injective
  have hsep : Algebra.IsSeparable F_[v] (AdjoinRoot (q : F_[v][X])) := inferInstance
  have := w.isPrime
  exact Ideal.inertiaDeg_pos w.asIdeal 𝒪_[v]

-- The base-changed curve is integral at every prime of `𝒪_v` when `W` is integral at `v`.
private lemma isIntegralAt_adicCompletion (v : HeightOneSpectrum (𝓞 F))
    (hW : W.IsIntegralAt (v.valuation F)) (P : HeightOneSpectrum 𝒪_[v]) :
    𝕎[v].IsIntegralAt (P.valuation F_[v]) :=
  have key (z : F) : P.valuation F_[v] (algebraMap F F_[v] z) = v.valuation F z :=
    v.valuation_adicCompletion_algebraMap P z
  ⟨(key W.a₁).trans_le hW.a₁, (key W.a₂).trans_le hW.a₂, (key W.a₃).trans_le hW.a₃,
    (key W.a₄).trans_le hW.a₄, (key W.a₆).trans_le hW.a₆⟩

/-- The class of (the image of) a unit of `𝒪_v` in the square classes of the étale algebra
of the base-changed curve. -/
private noncomputable def scalarClass (v : HeightOneSpectrum (𝓞 F)) (c : 𝒪_[v]ˣ) :
    Units.ModPow 𝕎[v].A 2 :=
  QuotientGroup.mk (Units.map (algebraMap F_[v] 𝕎[v].A).toMonoidHom
    (Units.map (algebraMap 𝒪_[v] F_[v]).toMonoidHom c))

-- The norm of a scalar class is the class of the scalar: the norm of a scalar is its cube.
private lemma normM_scalarClass (v : HeightOneSpectrum (𝓞 F)) (c : 𝒪_[v]ˣ) :
    normM (W := 𝕎[v]) (W.scalarClass v c) =
      QuotientGroup.mk (Units.map (algebraMap 𝒪_[v] F_[v]).toMonoidHom c) := by
  rw [scalarClass, normM, Units.ModPow.map_mk]
  have ha : Units.map (Algebra.norm F_[v])
      (Units.map (algebraMap F_[v] 𝕎[v].A).toMonoidHom
        (Units.map (algebraMap 𝒪_[v] F_[v]).toMonoidHom c)) =
      (Units.map (algebraMap 𝒪_[v] F_[v]).toMonoidHom c) ^ 3 := by
    refine Units.ext ?_
    rw [Units.val_pow_eq_pow_val]
    exact (Algebra.norm_algebraMap _).trans (by rw [𝕎[v].finrank_A])
  rw [ha]
  refine QuotientGroup.eq.mpr ⟨(Units.map (algebraMap 𝒪_[v] F_[v]).toMonoidHom c)⁻¹, ?_⟩
  change (Units.map (algebraMap 𝒪_[v] F_[v]).toMonoidHom c)⁻¹ ^ 2 = _
  group

-- For a non-square scalar, the norm of its class is nontrivial.
private lemma normM_scalarClass_ne_one (v : HeightOneSpectrum (𝓞 F)) {c : 𝒪_[v]ˣ}
    (hc : ¬ IsSquare (algebraMap 𝒪_[v] F_[v] (c : 𝒪_[v]))) :
    normM (W := 𝕎[v]) (W.scalarClass v c) ≠ 1 := by
  rw [W.normM_scalarClass v c, Ne, Units.ModPow.mk_eq_one_iff_isSquare]
  simpa using hc

variable [W.IsElliptic] [W.IsCharNeTwoNF]

/-- **Local image at a place with squarefree reduced cubic**: if the coefficients of `W` are
`v`-integral and `disc f` is a `v`-unit, the local descent image at `v` consists of unramified
classes, `im μ_v ≤ A_v(∅, 2)`.  Unlike the identification of the local image at a good place,
this imposes no condition at `2`, so it applies at even places whose reduced cubic is
squarefree; such places can therefore be dropped from the exceptional set `S` of the global
upper bound `A(S, 2)`. -/
theorem range_μ_le_selmerGroupA_empty {v : HeightOneSpectrum (𝓞 F)} [DecidableEq F_[v]]
    (hW : W.IsIntegralAt (v.valuation F)) (hd : v.valuation F W.f.discr = 1) :
    (μ (W := 𝕎[v])).range ≤ 𝕎[v].selmerGroupA 𝒪_[v] ∅ := by
  refine 𝕎[v].range_μ_le_selmerGroupA 𝒪_[v] ∅ (fun P _ ↦ W.isIntegralAt_adicCompletion v hW P)
    fun P _ ↦ ?_
  rw [W.baseChange_discr_f F_[v], v.valuation_adicCompletion_algebraMap P]; exact hd

section OddPlace

/-!
#### Effectively good places: `v(disc f) = exp (-1)`

At a place `v` with integral coefficients and `v(disc f) = exp (-1)`, the local image is
still unramified, by a norm-parity argument over the field factors of the completed étale
algebra: the ring of integers of each factor `F_v[X]/(q)` is a discrete valuation ring with
unique prime `factorPrime`, and the valuation of a norm is the `w`-adic valuation raised to
the inertia degree (`valued_norm_projFactor`, from
`IsDedekindDomain.HeightOneSpectrum.valued_norm_eq_pow_inertiaDeg`). Applying this to `f'(θ)`
expresses `v(disc f)` as the weighted product of the `w(f'(θ_q))`
(`prod_valuation_deriv`), so there is a unique *critical* factor `q₀`, with inertia degree
`1`; at every other factor `f' θ` is a unit (`exists_critical_factor`). For a point `(x, y)`
with `f(x) ≠ 0` the same product formula applied to `x - T` gives
`∏ w(x - θ_q) ^ f_q = v(y)²` (`prod_valuation_sub_root`); the non-critical components are
even by the generic Step-6 argument, and since `f_{q₀} = 1`, parity forces the critical
component to be even as well (`even_valuationOfNeZero_critical`). Rational `2`-torsion is
handled by `WeierstrassCurve.Affine.valuation_deriv_eval_eq_one`: `f'(x)` is a unit, since
`disc f = (fCofactor x).discr * f'(x)²` and `exp (-1)` is not a square.
-/

open AdjoinRoot IsDedekindDomain.HeightOneSpectrum WithZero

variable (v : HeightOneSpectrum (𝓞 F))

/- The set of factors of the base-changed cubic is a finite type. -/
@[implicit_reducible]
private noncomputable def instFintypeFactorsBaseChange : Fintype 𝕎[v].f.Factors :=
  have : Finite 𝕎[v].f.Factors := Polynomial.Factors.finite 𝕎[v].f_ne_zero
  Fintype.ofFinite _

attribute [local instance] instFintypeFactorsBaseChange

/- The ring of integers of a field factor of the completed étale algebra is a discrete
valuation ring; `factorPrime` is its unique height-one prime (the maximal ideal). -/
private noncomputable def factorPrime (q : 𝕎[v].f.Factors) :
    HeightOneSpectrum (𝕎[v].ringOfIntegersFactor 𝒪_[v] q) := by
  have hFD : FiniteDimensional F_[v] (AdjoinRoot (q : F_[v][X])) :=
    (AdjoinRoot.powerBasis' q.monic).finite
  have : Algebra.IsAlgebraic F_[v] (AdjoinRoot (q : F_[v][X])) := .of_finite ..
  have : CharZero F_[v] :=
    charZero_of_injective_algebraMap (algebraMap F F_[v]).injective
  have hsep : Algebra.IsSeparable F_[v] (AdjoinRoot (q : F_[v][X])) := inferInstance
  have hDed : IsDedekindDomain (integralClosure 𝒪_[v] (AdjoinRoot (q : F_[v][X]))) :=
    𝕎[v].isDedekindDomain_ringOfIntegersFactor 𝒪_[v] q
  exact IsDiscreteValuationRing.maximalIdeal _

-- Any height-one prime of the ring of integers of a field factor is `factorPrime`.
private lemma eq_factorPrime {q : 𝕎[v].f.Factors}
    (w w' : HeightOneSpectrum (𝕎[v].ringOfIntegersFactor 𝒪_[v] q)) : w = w' := by
  have hFD : FiniteDimensional F_[v] (AdjoinRoot (q : F_[v][X])) :=
    (AdjoinRoot.powerBasis' q.monic).finite
  have : Algebra.IsAlgebraic F_[v] (AdjoinRoot (q : F_[v][X])) := .of_finite ..
  have : CharZero F_[v] :=
    charZero_of_injective_algebraMap (algebraMap F F_[v]).injective
  have hsep : Algebra.IsSeparable F_[v] (AdjoinRoot (q : F_[v][X])) := inferInstance
  have hDed : IsDedekindDomain (integralClosure 𝒪_[v] (AdjoinRoot (q : F_[v][X]))) :=
    𝕎[v].isDedekindDomain_ringOfIntegersFactor 𝒪_[v] q
  rw [w.eq_maximalIdeal, w'.eq_maximalIdeal]

-- C1, instantiated at a field factor: the valuation of the norm is the `w`-adic valuation
-- raised to the inertia degree.
private lemma valued_norm_projFactor (q : 𝕎[v].f.Factors)
    (w : HeightOneSpectrum (𝕎[v].ringOfIntegersFactor 𝒪_[v] q))
    {z : AdjoinRoot (q : F_[v][X])} (hz : z ≠ 0) :
    Valued.v (Algebra.norm F_[v] z) =
      w.valuation (AdjoinRoot (q : F_[v][X])) z ^ w.asIdeal.inertiaDeg 𝒪_[v] := by
  have hFD : FiniteDimensional F_[v] (AdjoinRoot (q : F_[v][X])) :=
    (AdjoinRoot.powerBasis' q.monic).finite
  have : Algebra.IsAlgebraic F_[v] (AdjoinRoot (q : F_[v][X])) := .of_finite ..
  have : CharZero F_[v] :=
    charZero_of_injective_algebraMap (algebraMap F F_[v]).injective
  have hsep : Algebra.IsSeparable F_[v] (AdjoinRoot (q : F_[v][X])) := inferInstance
  have hDed : IsDedekindDomain (integralClosure 𝒪_[v] (AdjoinRoot (q : F_[v][X]))) :=
    𝕎[v].isDedekindDomain_ringOfIntegersFactor 𝒪_[v] q
  have hFrac : IsFractionRing (integralClosure 𝒪_[v] (AdjoinRoot (q : F_[v][X])))
      (AdjoinRoot (q : F_[v][X])) :=
    isFractionRing_ringOfIntegersFactor (W := 𝕎[v]) 𝒪_[v] q
  exact valued_norm_eq_pow_inertiaDeg (K := F) v (AdjoinRoot (q : F_[v][X])) w hz

-- `f'` does not vanish in any field factor: `f` is separable.
private lemma mk_derivative_ne_zero (q : 𝕎[v].f.Factors) :
    AdjoinRoot.mk (q : F_[v][X]) (derivative 𝕎[v].f) ≠ 0 := by
  rw [Ne, AdjoinRoot.mk_eq_zero]
  intro hdvd
  obtain ⟨a, b, hab⟩ := separable_f 𝕎[v]
  exact q.prime.not_isUnit <| isUnit_of_dvd_one <|
    hab ▸ dvd_add (q.dvd.mul_left a) (hdvd.mul_left b)

-- Step 1: the product over the factors of the `w`-valuations of `f'(θ)`, weighted by the
-- inertia degrees, is the `v`-valuation of `disc f`.
private lemma prod_valuation_deriv :
    ∏ q : 𝕎[v].f.Factors, (W.factorPrime v q).valuation (AdjoinRoot (q : F_[v][X]))
        (AdjoinRoot.mk (q : F_[v][X]) (derivative 𝕎[v].f))
        ^ (W.factorPrime v q).asIdeal.inertiaDeg 𝒪_[v] =
      v.valuation F W.f.discr := by
  have : CharZero F_[v] :=
    charZero_of_injective_algebraMap (algebraMap F F_[v]).injective
  calc ∏ q : 𝕎[v].f.Factors, (W.factorPrime v q).valuation (AdjoinRoot (q : F_[v][X]))
        (AdjoinRoot.mk (q : F_[v][X]) (derivative 𝕎[v].f))
        ^ (W.factorPrime v q).asIdeal.inertiaDeg 𝒪_[v]
      = ∏ q : 𝕎[v].f.Factors, Valued.v (Algebra.norm F_[v] (projFactor 𝕎[v].f_ne_zero
          𝕎[v].squarefree_f q (AdjoinRoot.mk 𝕎[v].f (derivative 𝕎[v].f)))) := by
        refine Finset.prod_congr rfl fun q _ ↦ ?_
        rw [projFactor_mk,
          W.valued_norm_projFactor v q (W.factorPrime v q) (W.mk_derivative_ne_zero v q)]
    _ = Valued.v (Algebra.norm F_[v] (AdjoinRoot.mk 𝕎[v].f (derivative 𝕎[v].f))) := by
        rw [norm_eq_prod_norm_projFactor 𝕎[v].f_ne_zero 𝕎[v].squarefree_f, map_prod]
    _ = v.valuation F W.f.discr := by
        rw [𝕎[v].norm_mk_derivative_f three_ne_zero, Valuation.map_neg,
          W.baseChange_discr_f F_[v]]
        exact v.valuedAdicCompletion_eq_valuation' _

/-- In `ℤᵐ⁰`, if a product `∏ i, t i ^ e i` of elements `t i ≤ 1` with exponents `e i ≥ 1`
equals `exp (-1)`, then all factors but one are `1`, and the exponent of that one is `1`. -/
theorem _root_.WithZero.exists_eq_one_and_forall_ne_eq_one_of_prod_pow_eq_exp_neg_one
    {ι : Type*} [Fintype ι] {t : ι → ℤᵐ⁰} {e : ι → ℕ} (ht : ∀ i, t i ≤ 1) (he : ∀ i, 1 ≤ e i)
    (hprod : ∏ i, t i ^ e i = exp (-1)) : ∃ i₀, e i₀ = 1 ∧ ∀ i ≠ i₀, t i = 1 := by
  have ht0 (i : ι) : t i ≠ 0 :=
    ne_zero_pow (Nat.one_le_iff_ne_zero.mp (he i))
      (Finset.prod_ne_zero_iff.mp (hprod ▸ exp_ne_zero) i (Finset.mem_univ i))
  have hl (i : ι) : log (t i) ≤ 0 := by
    simpa using (log_le_log (ht0 i) one_ne_zero).mpr (ht i)
  obtain ⟨i₀, he₁, -, hrest⟩ :=
    exists_unique_neg_one_of_sum hl he (by rw [sum_mul_log_eq ht0 e hprod, log_exp])
  exact ⟨i₀, he₁, fun i hi ↦ by rw [← exp_log (ht0 i), hrest i hi, exp_zero]⟩

-- Step 2: at a place with `v (disc f) = exp (-1)` there is a unique "critical" factor;
-- it has inertia degree `1`, and at every other factor `f' θ` is a `w`-unit.
private lemma exists_critical_factor (hW : W.IsIntegralAt (v.valuation F))
    (hd : v.valuation F W.f.discr = exp (-1)) :
    ∃ q₀ : 𝕎[v].f.Factors, (W.factorPrime v q₀).asIdeal.inertiaDeg 𝒪_[v] = 1 ∧
      ∀ q, q ≠ q₀ → ∀ w : HeightOneSpectrum (𝕎[v].ringOfIntegersFactor 𝒪_[v] q),
        w.valuation (AdjoinRoot (q : F_[v][X]))
          (AdjoinRoot.mk (q : F_[v][X]) (derivative 𝕎[v].f)) = 1 := by
  have hint (q : 𝕎[v].f.Factors) (w : HeightOneSpectrum (𝕎[v].ringOfIntegersFactor 𝒪_[v] q)) :
      w.valuation (AdjoinRoot (q : F_[v][X]))
        (AdjoinRoot.mk (q : F_[v][X]) (derivative 𝕎[v].f)) ≤ 1 := by
    rw [𝕎[v].mk_derivative_f (q : F_[v][X])]
    exact 𝕎[v].valuation_deriv_root_le_one 𝒪_[v] q (W.isIntegralAt_adicCompletion v hW _)
  obtain ⟨q₀, he₁, hrest⟩ := WithZero.exists_eq_one_and_forall_ne_eq_one_of_prod_pow_eq_exp_neg_one
    (fun q ↦ hint q _) (fun q ↦ W.one_le_inertiaDeg v q _) (by rw [W.prod_valuation_deriv v, hd])
  exact ⟨q₀, he₁, fun q hq w ↦ by rw [W.eq_factorPrime v w (W.factorPrime v q), hrest q hq]⟩

-- Step 3: the product over the factors of the `w`-valuations of `x - θ`, weighted by the
-- inertia degrees, is the square `v(y)²`.
private lemma prod_valuation_sub_root {x y : F_[v]} (h : 𝕎[v].toAffine.Equation x y)
    (hx : 𝕎[v].f.eval x ≠ 0) :
    ∏ q : 𝕎[v].f.Factors, (W.factorPrime v q).valuation (AdjoinRoot (q : F_[v][X]))
        (projFactor 𝕎[v].f_ne_zero 𝕎[v].squarefree_f q (AdjoinRoot.mk 𝕎[v].f (C x - X)))
        ^ (W.factorPrime v q).asIdeal.inertiaDeg 𝒪_[v] =
      Valued.v y ^ 2 := by
  calc ∏ q : 𝕎[v].f.Factors, (W.factorPrime v q).valuation (AdjoinRoot (q : F_[v][X]))
        (projFactor 𝕎[v].f_ne_zero 𝕎[v].squarefree_f q (AdjoinRoot.mk 𝕎[v].f (C x - X)))
        ^ (W.factorPrime v q).asIdeal.inertiaDeg 𝒪_[v]
      = ∏ q : 𝕎[v].f.Factors, Valued.v (Algebra.norm F_[v] (projFactor 𝕎[v].f_ne_zero
          𝕎[v].squarefree_f q (AdjoinRoot.mk 𝕎[v].f (C x - X)))) := by
        refine Finset.prod_congr rfl fun q _ ↦ ?_
        rw [W.valued_norm_projFactor v q (W.factorPrime v q)
          ((isUnit_mk_sub_X_of_eval_f_ne_zero hx).map
            (projFactor 𝕎[v].f_ne_zero 𝕎[v].squarefree_f q)).ne_zero]
    _ = Valued.v (Algebra.norm F_[v] (AdjoinRoot.mk 𝕎[v].f (C x - X))) := by
        rw [norm_eq_prod_norm_projFactor 𝕎[v].f_ne_zero 𝕎[v].squarefree_f, map_prod]
    _ = Valued.v y ^ 2 := by
        rw [AdjoinRoot.norm_mk_C_sub_X 𝕎[v].monic_f,
          (equation_iff_eval_f_eq_sq 𝕎[v].toAffine x y).mp h, map_pow]

-- At a factor where `f' θ` is a unit, the valuation of `x - θ` is even: this is
-- `WeierstrassCurve.Affine.even_valuationOfNeZero_sub_root`, in the `log ∘ valuation` form that
-- `even_log_of_prod_eq_sq` consumes.
private lemma even_log_valuation_projFactor (hW : W.IsIntegralAt (v.valuation F))
    {x y : F_[v]} (h : 𝕎[v].toAffine.Equation x y) (hx : 𝕎[v].f.eval x ≠ 0)
    {q : 𝕎[v].f.Factors}
    (hq : (W.factorPrime v q).valuation (AdjoinRoot (q : F_[v][X]))
      (AdjoinRoot.mk (q : F_[v][X]) (derivative 𝕎[v].f)) = 1) :
    (2 : ℤ) ∣ log ((W.factorPrime v q).valuation (AdjoinRoot (q : F_[v][X]))
      (projFactor 𝕎[v].f_ne_zero 𝕎[v].squarefree_f q (AdjoinRoot.mk 𝕎[v].f (C x - X)))) := by
  have hu := (isUnit_mk_sub_X_of_eval_f_ne_zero hx).map
    (projFactor 𝕎[v].f_ne_zero 𝕎[v].squarefree_f q)
  rw [← hu.unit_spec, ← valuationOfNeZero_eq]
  exact 𝕎[v].even_valuationOfNeZero_sub_root 𝒪_[v] q h hx hu.unit
    (hu.unit_spec.trans (𝕎[v].projFactor_mk_C_sub_X x q)) _
    (W.isIntegralAt_adicCompletion v hW _) (by rwa [← 𝕎[v].mk_derivative_f (q : F_[v][X])])

/- At the critical factor, evenness of `w(x - θ)` follows from norm parity: the weighted
product of the valuations over all factors is the square `v(y)²`, the non-critical components
are even by `even_log_valuation_projFactor`, and the critical weight is `1`. -/
private lemma even_valuationOfNeZero_critical (hW : W.IsIntegralAt (v.valuation F))
    {x y : F_[v]} (h : 𝕎[v].toAffine.Equation x y) (hx : 𝕎[v].f.eval x ≠ 0)
    {q₀ : 𝕎[v].f.Factors} (he : (W.factorPrime v q₀).asIdeal.inertiaDeg 𝒪_[v] = 1)
    (hother : ∀ q, q ≠ q₀ → ∀ w : HeightOneSpectrum (𝕎[v].ringOfIntegersFactor 𝒪_[v] q),
      w.valuation (AdjoinRoot (q : F_[v][X]))
        (AdjoinRoot.mk (q : F_[v][X]) (derivative 𝕎[v].f)) = 1)
    (u : (AdjoinRoot (q₀ : F_[v][X]))ˣ)
    (hu : (u : AdjoinRoot (q₀ : F_[v][X])) =
      projFactor 𝕎[v].f_ne_zero 𝕎[v].squarefree_f q₀ (AdjoinRoot.mk 𝕎[v].f (C x - X)))
    (w : HeightOneSpectrum (𝕎[v].ringOfIntegersFactor 𝒪_[v] q₀)) :
    (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) := by
  obtain rfl := W.eq_factorPrime v w (W.factorPrime v q₀)
  have hdvd := even_log_of_prod_eq_sq
    (fun q ↦ ((W.factorPrime v q).valuation _).ne_zero_iff.mpr
      ((isUnit_mk_sub_X_of_eval_f_ne_zero hx).map
        (projFactor 𝕎[v].f_ne_zero 𝕎[v].squarefree_f q)).ne_zero)
    he (fun q hq ↦ W.even_log_valuation_projFactor v hW h hx (hother q hq _))
    (W.prod_valuation_sub_root v h hx)
  rwa [← hu, ← valuationOfNeZero_eq] at hdvd

/- The `2`-torsion case: with integral coefficients and `exp (-1) ≤ v(disc f)`, `f'(x)` is a
unit at every rational `2`-torsion `x`, so the representative is a unit at every prime of
every factor. -/
private lemma mem_selmerGroupFactor_empty_of_eval_f_eq_zero (hW : W.IsIntegralAt (v.valuation F))
    (hd : exp (-1 : ℤ) ≤ v.valuation F W.f.discr) {x : F_[v]} (hx : 𝕎[v].f.eval x = 0)
    (q : 𝕎[v].f.Factors) :
    (((isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero hx).map
      (projFactor 𝕎[v].f_ne_zero 𝕎[v].squarefree_f q)).unit :
        Units.ModPow (AdjoinRoot (q : F_[v][X])) 2) ∈ 𝕎[v].selmerGroupFactor 𝒪_[v] ∅ q := by
  rw [𝕎[v].mem_selmerGroupFactor_unit_iff 𝒪_[v] ∅ q]
  intro w _
  set u := ((isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero hx).map
    (projFactor 𝕎[v].f_ne_zero 𝕎[v].squarefree_f q)).unit with hudef
  have hdisc : exp (-1 : ℤ) ≤ (w.under 𝒪_[v]).valuation F_[v] 𝕎[v].f.discr := by
    rw [W.baseChange_discr_f F_[v], v.valuation_adicCompletion_algebraMap]
    exact hd
  have hval : w.valuation (AdjoinRoot (q : F_[v][X])) (u : AdjoinRoot (q : F_[v][X])) = 1 := by
    rw [hudef, IsUnit.unit_spec, 𝕎[v].projFactor_mk_C_sub_X_add_fCofactor x q]
    exact 𝕎[v].valuation_projFactor_torsion_eq_one 𝒪_[v] q
      (W.isIntegralAt_adicCompletion v hW _) hx
      (𝕎[v].valuation_deriv_eval_eq_one hx
        (W.isIntegralAt_adicCompletion v hW _) hdisc)
  simpa using w.dvd_toAdd_valuationOfNeZero (n := 2) (z := 1) (by simp [hval])

-- The generic case at `v(disc f) = exp (-1)`: split into the critical factor (norm parity)
-- and the others (generic argument with `f' θ` a unit).
private lemma mem_selmerGroupFactor_empty_of_eval_f_ne_zero (hW : W.IsIntegralAt (v.valuation F))
    (hd : v.valuation F W.f.discr = exp (-1)) {x y : F_[v]}
    (h : 𝕎[v].toAffine.Equation x y) (hx : 𝕎[v].f.eval x ≠ 0) (q : 𝕎[v].f.Factors) :
    (((isUnit_mk_sub_X_of_eval_f_ne_zero hx).map
      (projFactor 𝕎[v].f_ne_zero 𝕎[v].squarefree_f q)).unit :
        Units.ModPow (AdjoinRoot (q : F_[v][X])) 2) ∈ 𝕎[v].selmerGroupFactor 𝒪_[v] ∅ q := by
  rw [𝕎[v].mem_selmerGroupFactor_unit_iff 𝒪_[v] ∅ q]
  intro w _
  obtain ⟨q₀, he, hother⟩ := W.exists_critical_factor v hW hd
  rcases eq_or_ne q q₀ with rfl | hq
  · exact W.even_valuationOfNeZero_critical v hW h hx he hother _
      (IsUnit.unit_spec _) w
  · refine 𝕎[v].even_valuationOfNeZero_sub_root 𝒪_[v] q h hx _ ?_ w
      (W.isIntegralAt_adicCompletion v hW _)
      (𝕎[v].mk_derivative_f (q : F_[v][X]) ▸ hother q hq w)
    exact (IsUnit.unit_spec _).trans (𝕎[v].projFactor_mk_C_sub_X x q)

/-- **Local image at a place with `v(disc f) ≥ exp (-1)`**: if the coefficients of `W` are
`v`-integral and the valuation of `disc f` is `1` or `exp (-1)`, the local descent image at
`v` consists of unramified classes, `im μ_v ≤ A_v(∅, 2)`; such places are thereby
"effectively good" for the `2`-Selmer group. In particular this applies at odd places where
the valuation of `Δ` is `1` or `exp (-1)`.

Notably, no condition at `2` is needed: the norm-parity argument over the field factors of
the completed étale algebra is uniform in the residue characteristic. -/
theorem range_μ_le_selmerGroupA_empty_of_exp_neg_one_le_discr {v : HeightOneSpectrum (𝓞 F)}
    [DecidableEq F_[v]]
    (hW : W.IsIntegralAt (v.valuation F)) (hd : exp (-1 : ℤ) ≤ v.valuation F W.f.discr) :
    (μ (W := 𝕎[v])).range ≤ 𝕎[v].selmerGroupA 𝒪_[v] ∅ := by
  rcases eq_exp_neg_one_or_eq_one hd (W.valuation_discr_le_one hW)
    with hd1 | hd1
  · rintro _ ⟨P, rfl⟩
    obtain ⟨P, rfl⟩ := Multiplicative.ofAdd.surjective P
    rw [μ_apply]
    match P with
    | 0 => rw [μ₀_zero]; exact one_mem _
    | .some x y h =>
      rw [μ₀_some, mem_selmerGroupA_iff]
      intro q
      rcases eq_or_ne (𝕎[v].f.eval x) 0 with hx | hx
      · rw [μX_of_eval_f_eq_zero hx, AdjoinRoot.modPowEquivPiFactors_unit]
        exact W.mem_selmerGroupFactor_empty_of_eval_f_eq_zero v hW hd hx q
      · rw [μX_of_eval_f_ne_zero hx, AdjoinRoot.modPowEquivPiFactors_unit]
        exact W.mem_selmerGroupFactor_empty_of_eval_f_ne_zero v hW hd1 h.1 hx q
  · exact W.range_μ_le_selmerGroupA_empty hW hd1

end OddPlace

open AdjoinRoot in
-- `WeierstrassCurve.Affine.map_projFactor` on units: the base-change maps of the field factors
-- are compatible with the CRT projections of the unit groups.
private lemma units_map_projFactor {v : HeightOneSpectrum (𝓞 F)} {p : W.f.Factors}
    {q : 𝕎[v].f.Factors} (hq : (q : F_[v][X]) ∣ (p : F[X]).map (algebraMap F F_[v]))
    (a : W.Aˣ) :
    Units.map (AdjoinRoot.map (algebraMap F F_[v]) _ _ hq : _ →* _)
        (Units.map (projFactor W.f_ne_zero W.squarefree_f p).toMonoidHom a) =
      Units.map (projFactor 𝕎[v].f_ne_zero 𝕎[v].squarefree_f q).toMonoidHom
        (Units.map (W.mapA F_[v]).toMonoidHom a) :=
  Units.ext (W.map_projFactor v hq a)

open AdjoinRoot in
/-- Semilocal comparison, global to local: an `S`-unramified square class localizes to a fully
unramified class at every finite place outside `S`.

Each monic irreducible factor `q` of `f` over `F_v` divides the image of a factor `p` of `f`;
the induced embedding `F[X]/(p) → F_v[X]/(q)` restricts to the rings of integers, the prime
of the local ring of integers contracts to a prime `w ∣ v`, and the local valuation is the
`w`-adic one raised to the ramification index, so evenness transfers. -/
theorem localRes_mem_selmerGroupA {v : HeightOneSpectrum (𝓞 F)}
    {S : Set (HeightOneSpectrum (𝓞 F))} (hv : v ∉ S) {m : W.M}
    (hm : m ∈ W.selmerGroupA (𝓞 F) S) :
    W.localRes F_[v] m ∈ 𝕎[v].selmerGroupA 𝒪_[v] ∅ := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective _ m
  simp only [QuotientGroup.mk'_apply] at hm ⊢
  rw [mem_selmerGroupA_unit_iff] at hm
  rw [W.localRes_mem_selmerGroupA_iff v ∅ a]
  intro q w _
  -- find the global factor `p` below the local factor `q`
  obtain ⟨p, hq⟩ := Polynomial.Factors.exists_dvd_map (algebraMap F F_[v])
    W.f_ne_zero q.prime (q.dvd.trans (W.baseChange_f F_[v]).dvd)
  -- transport the global unramifiedness at the prime below `w` along the embedding
  rw [← W.units_map_projFactor hq]
  refine HeightOneSpectrum.dvd_toAdd_valuationOfNeZero_map
    (AdjoinRoot.map (algebraMap F F_[v]) _ _ hq) (W.integerMapOfDvd v hq)
    (W.algebraMap_comp_integerMapOfDvd v hq) w (W.comap_integerMapOfDvd_ne_bot v hq w) _
    (hm p _ fun hmem ↦ hv ?_)
  rw [← W.under_comapOfNeBot_integerMapOfDvd v hq w]
  exact (HeightOneSpectrum.mem_primesAbove_iff (𝓞 F) _ _ _).mp hmem

open AdjoinRoot in
/-- Semilocal comparison, local to global: a square class that localizes to an unramified
class at every finite place is `S`-unramified.

Every prime `w` of a field factor `F[X]/(p)` above a place `v ∉ S` arises from a factor of
`f` over `F_v`: the minimal polynomial of the image of the root in the completion at `w`
(`localFactor`). Evenness of the valuation transports from the primes of the local ring of
integers through the completion `(F[X]/(p))_w` back to `w`. -/
theorem mem_selmerGroupA_of_forall_localRes {S : Set (HeightOneSpectrum (𝓞 F))} {m : W.M}
    (hm : ∀ v ∉ S, W.localRes F_[v] m ∈ 𝕎[v].selmerGroupA 𝒪_[v] ∅) :
    m ∈ W.selmerGroupA (𝓞 F) S := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective _ m
  simp only [QuotientGroup.mk'_apply]
  rw [mem_selmerGroupA_unit_iff]
  intro p w hw
  have hv : w.under (𝓞 F) ∉ S := W.under_notMem_of_notMem_primesAbove (𝓞 F) p hw
  refine W.dvd_toAdd_valuationOfNeZero_of_localFactor (w.under (𝓞 F)) p w a ?_
  refine (W.localRes_mem_selmerGroupA_iff (w.under (𝓞 F)) _ a).mp (hm _ hv) _ _ fun hc ↦ ?_
  exact Set.notMem_empty _ ((HeightOneSpectrum.mem_primesAbove_iff _ _ _ _).mp hc)

/-!
### The size of the local images

For a completion `F_v`, the image of the local descent map
`μ_v : E(F_v)/2E(F_v) ↪ Units.ModPow A_v 2` has order `#E(F_v)[2] · ‖2‖_v⁻¹`. This comes in
three flavors: at a finite place `‖2‖_v⁻¹ = (#𝔽_v)^(v(2))` (so the factor is `1` when the
residue characteristic is odd), at a real place `‖2‖_v⁻¹ = 1/2`, and at a complex place
`‖2‖_v⁻¹ = 1/4` (so the image is trivial). These formulas certify that a candidate list of
local points generates the full local image.
-/

/-- The quotient of the ring of integers of the completion of `K` at `v` by the `e`-th power of
its maximal ideal has `#(R ⧸ v) ^ e` elements. -/
theorem _root_.IsDedekindDomain.HeightOneSpectrum.card_quot_maximalIdeal_pow_adicCompletionIntegers
    {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
    [IsFractionRing R K] (v : HeightOneSpectrum R) (e : ℕ) :
    Nat.card (v.adicCompletionIntegers K ⧸
        IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ e) =
      Nat.card (R ⧸ v.asIdeal) ^ e := by
  rw [← Submodule.cardQuot_apply, cardQuot_pow_of_prime (IsDiscreteValuationRing.not_a_field _),
    Submodule.cardQuot_apply,
    ← Nat.card_congr (v.residueFieldEquivAdicCompletionIntegers (K := K)).toEquiv]

/-- A nonzero element `r` of `R` generates the `n`-th power of the maximal ideal of the ring of
integers of the completion at `v`, where `n` is the multiplicity of `v` in `(r)`. -/
theorem _root_.IsDedekindDomain.HeightOneSpectrum.span_singleton_algebraMap_eq_maximalIdeal_pow
    {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
    [IsFractionRing R K] (v : HeightOneSpectrum R) {r : R} (hr : r ≠ 0) :
    Ideal.span {algebraMap R (v.adicCompletionIntegers K) r} =
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^
        (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {r})).factors := by
  refine v.span_singleton_eq_maximalIdeal_pow ((v.valuedAdicCompletion_eq_valuation r).trans ?_)
  rw [v.valuation_of_algebraMap, v.intValuation_if_neg hr]

-- `#(𝒪_v/2𝒪_v) = (#𝔽_v)^(v(2))`: the ideal `(2)` of `𝒪_v` is the `v(2)`-th power of its
-- maximal ideal.
private lemma index_range_nsmul_two (v : HeightOneSpectrum (𝓞 F)) :
    (nsmulAddMonoidHom (α := 𝒪_[v]) 2).range.index =
      Nat.card (𝓞 F ⧸ v.asIdeal) ^
        (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {(2 : 𝓞 F)})).factors := by
  rw [AddMonoidHom.range_nsmulAddMonoidHom, Nat.cast_ofNat,
    ← v.card_quot_maximalIdeal_pow_adicCompletionIntegers (K := F),
    ← v.span_singleton_algebraMap_eq_maximalIdeal_pow two_ne_zero, map_ofNat]
  rfl

/-- The size of the local image at a finite place `v`:
`#(im μ_v) = #E(F_v)[2] · (#𝔽_v)^(v(2))`. For odd residue characteristic the second factor
is `1`; the general formula is `#E(F_v)[2] · ‖2‖_v⁻¹`.

The formal-group input (proved in `EllipticCurves.WeierstrassFormalGroup.Filtration`) is
that a finite-index subgroup of `E(F_v)` is isomorphic to `(𝒪_v, +)`; the quantity
`#(G/2G) / #G[2]` is insensitive to passing to that subgroup
(`AddSubgroup.index_range_nsmul_mul_card_ker`), and for `(𝒪_v, +)` it is
`#(𝒪_v/2𝒪_v) = (#𝔽_v)^(v(2))`. -/
theorem card_range_μ_adicCompletion (v : HeightOneSpectrum (𝓞 F)) [DecidableEq F_[v]] :
    Nat.card (μ (W := 𝕎[v])).range =
      Nat.card (nsmulAddMonoidHom (α := 𝕎[v].Point) 2).ker *
        Nat.card (𝓞 F ⧸ v.asIdeal) ^
          (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {(2 : 𝓞 F)})).factors := by
  obtain ⟨U, hUfin, ⟨e⟩⟩ :=
    exists_finiteIndex_addSubgroup_equiv_adicCompletionIntegers v 𝕎[v]
  -- `#(im μ) = [E(F_v) : 2·E(F_v)]`
  rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange (μ (W := 𝕎[v]))).toEquiv,
    ker_μ_eq, ← Subgroup.index_eq_card, AddSubgroup.index_toSubgroup]
  -- the multiplication-by-2 kernel of `U ≃+ 𝒪_v` is trivial, as `𝒪_v` is torsion-free
  have hczO : CharZero 𝒪_[v] :=
    charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective (𝓞 F) 𝒪_[v])
  have hker : Nat.card ((nsmulAddMonoidHom (α := U) 2)).ker = 1 := by
    have : HasUniqueDiv U := Function.Injective.hasUniqueDiv e.toAddMonoidHom e.injective
    rw [AddMonoidHom.ker_nsmulAddMonoidHom two_ne_zero]
    exact AddSubgroup.card_bot
  -- the Euler-characteristic identity for the finite-index subgroup `U`
  have hchi := AddSubgroup.index_range_nsmul_mul_card_ker U 2
  rw [hker, mul_one] at hchi
  rw [hchi]
  congr 1
  -- transport `[U : 2U]` to `𝒪_v` and count there
  rw [e.index_range_nsmulAddMonoidHom 2, index_range_nsmul_two v]

/-- The size of the local image at a finite place of odd residue characteristic:
`#(im μ_v) = #E(F_v)[2]`. -/
theorem card_range_μ_adicCompletion_of_two_notMem {v : HeightOneSpectrum (𝓞 F)}
    [DecidableEq F_[v]] (hv : (2 : 𝓞 F) ∉ v.asIdeal) :
    Nat.card (μ (W := 𝕎[v])).range =
      Nat.card (nsmulAddMonoidHom (α := 𝕎[v].Point) 2).ker := by
  have h0 : (Associates.mk v.asIdeal).count
      (Associates.mk (Ideal.span {(2 : 𝓞 F)})).factors = 0 := by
    by_contra h
    have h1 := (v.le_count_iff two_ne_zero 1).mp (Nat.one_le_iff_ne_zero.mpr h)
    rw [pow_one] at h1
    exact hv h1
  rw [W.card_range_μ_adicCompletion v, h0, pow_zero, mul_one]

section LocalCount

open AdjoinRoot IsDedekindDomain.HeightOneSpectrum

variable (v : HeightOneSpectrum (𝓞 F))

attribute [local instance] instFintypeFactorsBaseChange

-- The projection of a scalar to a field factor is the scalar.
private lemma projFactor_algebraMap (q : 𝕎[v].f.Factors) (c : F_[v]) :
    projFactor 𝕎[v].f_ne_zero 𝕎[v].squarefree_f q (algebraMap F_[v] 𝕎[v].A c) =
      algebraMap F_[v] (AdjoinRoot (q : F_[v][X])) c := by
  rw [AdjoinRoot.algebraMap_eq, ← AdjoinRoot.mk_C (f := 𝕎[v].f) c, projFactor_mk,
    AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq]

-- The component of a scalar unit of `𝒪_v` in a field factor has valuation `1` everywhere:
-- it is the image of a unit of the factor's ring of integers.
private lemma valuation_projFactor_scalar (q : 𝕎[v].f.Factors)
    (w : HeightOneSpectrum (𝕎[v].ringOfIntegersFactor 𝒪_[v] q)) (c : 𝒪_[v]ˣ) :
    w.valuation (AdjoinRoot (q : F_[v][X]))
      ((Units.map (projFactor 𝕎[v].f_ne_zero 𝕎[v].squarefree_f q).toMonoidHom
        (Units.map (algebraMap F_[v] 𝕎[v].A).toMonoidHom
          (Units.map (algebraMap 𝒪_[v] F_[v]).toMonoidHom c)) :
        AdjoinRoot (q : F_[v][X]))) = 1 := by
  simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
  rw [W.projFactor_algebraMap v q,
    ← IsScalarTower.algebraMap_apply 𝒪_[v] F_[v] (AdjoinRoot (q : F_[v][X])),
    IsScalarTower.algebraMap_apply 𝒪_[v] (𝕎[v].ringOfIntegersFactor 𝒪_[v] q)
      (AdjoinRoot (q : F_[v][X])),
    valuation_of_algebraMap]
  refine (intValuation_eq_one_iff_mem_primeCompl _ _).mpr fun hmem ↦ ?_
  exact w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem
    (c.isUnit.map (algebraMap 𝒪_[v] (𝕎[v].ringOfIntegersFactor 𝒪_[v] q))))

variable {v}

-- The class of a scalar unit of `𝒪_v` is unramified.
private lemma scalarClass_mem_selmerGroupA (c : 𝒪_[v]ˣ) :
    W.scalarClass v c ∈ 𝕎[v].selmerGroupA 𝒪_[v] ∅ := by
  rw [scalarClass, mem_selmerGroupA_unit_iff]
  intro q w _
  have hdvd := w.dvd_toAdd_valuationOfNeZero (n := 2) (z := 1)
    (u := Units.map (projFactor 𝕎[v].f_ne_zero 𝕎[v].squarefree_f q).toMonoidHom
      (Units.map (algebraMap F_[v] 𝕎[v].A).toMonoidHom
        (Units.map (algebraMap 𝒪_[v] F_[v]).toMonoidHom c)))
    (by rw [W.valuation_projFactor_scalar v q w c]; simp)
  simpa using hdvd

-- The cardinality of `A(∅, 2)` is the product of the factor contributions.
private lemma card_selmerGroupA_eq_prod :
    Nat.card (𝕎[v].selmerGroupA 𝒪_[v] ∅) =
      ∏ q : 𝕎[v].f.Factors, Nat.card (𝕎[v].selmerGroupFactor 𝒪_[v] ∅ q) := by
  calc Nat.card (𝕎[v].selmerGroupA 𝒪_[v] ∅)
      = Nat.card (𝕎[v].selmerGroupPi 𝒪_[v] ∅) :=
        Nat.card_congr (Equiv.subtypeEquiv (AdjoinRoot.modPowEquivPiFactors
          𝕎[v].f_ne_zero 𝕎[v].squarefree_f 2).toEquiv fun _ ↦ Iff.rfl)
    _ = Nat.card ((q : 𝕎[v].f.Factors) → (𝕎[v].selmerGroupFactor 𝒪_[v] ∅ q)) := by
        refine Nat.card_congr ((Equiv.subtypeEquivRight fun x ↦ ?_).trans Equiv.subtypePiEquivPi)
        simp [selmerGroupPi, Subgroup.mem_pi]
    _ = ∏ q : 𝕎[v].f.Factors, Nat.card (𝕎[v].selmerGroupFactor 𝒪_[v] ∅ q) := Nat.card_pi

-- Each factor contributes exactly two square classes at odd residue characteristic.
private lemma card_selmerGroupFactor (h2 : (2 : 𝓞 F) ∉ v.asIdeal) (q : 𝕎[v].f.Factors) :
    Nat.card (𝕎[v].selmerGroupFactor 𝒪_[v] ∅ q) = 2 := by
  -- instances for the interface statement
  have hFD : FiniteDimensional F_[v] (AdjoinRoot (q : F_[v][X])) :=
    (AdjoinRoot.powerBasis' q.monic).finite
  have : Algebra.IsAlgebraic F_[v] (AdjoinRoot (q : F_[v][X])) := .of_finite ..
  have : CharZero F_[v] :=
    charZero_of_injective_algebraMap (algebraMap F F_[v]).injective
  have hsep : Algebra.IsSeparable F_[v] (AdjoinRoot (q : F_[v][X])) := inferInstance
  have hDed : IsDedekindDomain (integralClosure 𝒪_[v] (AdjoinRoot (q : F_[v][X]))) :=
    𝕎[v].isDedekindDomain_ringOfIntegersFactor 𝒪_[v] q
  have hFrac : IsFractionRing (integralClosure 𝒪_[v] (AdjoinRoot (q : F_[v][X])))
      (AdjoinRoot (q : F_[v][X])) :=
    isFractionRing_ringOfIntegersFactor (W := 𝕎[v]) 𝒪_[v] q
  -- identify the factor Selmer group with `L(∅, 2)` and count via the interface statement
  rw [selmerGroupFactor, IsDedekindDomain.selmerGroupAbove_empty]
  exact HeightOneSpectrum.card_selmerGroup_integralClosure (K := F) v
    (AdjoinRoot (q : F_[v][X])) h2

-- The cardinality of `A(∅, 2)` is `2 ^ g`, for `g` the number of factors of `f` over `F_v`.
private lemma card_selmerGroupA_eq_two_pow (h2 : (2 : 𝓞 F) ∉ v.asIdeal) :
    Nat.card (𝕎[v].selmerGroupA 𝒪_[v] ∅) = 2 ^ Nat.card 𝕎[v].f.Factors := by
  rw [W.card_selmerGroupA_eq_prod (v := v),
    Finset.prod_congr rfl fun q _ ↦ W.card_selmerGroupFactor h2 q, Finset.prod_const,
    Finset.card_univ, Nat.card_eq_fintype_card]

-- In particular, `A(∅, 2)` is finite at odd residue characteristic.
private lemma finite_selmerGroupA_adicCompletionIntegers (h2 : (2 : 𝓞 F) ∉ v.asIdeal) :
    Finite (𝕎[v].selmerGroupA 𝒪_[v] ∅) := by
  refine (Nat.card_ne_zero.mp ?_).2
  rw [W.card_selmerGroupA_eq_two_pow h2]
  positivity

-- The norm condition cuts `A(∅, 2)` at least in half: the class of a non-square scalar
-- unit (which exists, `exists_unit_not_isSquare`) is unramified with nontrivial norm.
private lemma two_mul_card_inf_ker_le (h2 : (2 : 𝓞 F) ∉ v.asIdeal) :
    2 * Nat.card (𝕎[v].selmerGroupA 𝒪_[v] ∅ ⊓ (normM (W := 𝕎[v])).ker :
        Subgroup (Units.ModPow 𝕎[v].A 2)) ≤
      Nat.card (𝕎[v].selmerGroupA 𝒪_[v] ∅) := by
  have := W.finite_selmerGroupA_adicCompletionIntegers h2
  obtain ⟨c, hc⟩ := v.exists_unit_not_isSquare (K := F) h2
  exact Subgroup.two_mul_card_inf_ker_le _ (W.scalarClass_mem_selmerGroupA c)
    (W.normM_scalarClass_ne_one v hc)

end LocalCount

attribute [local instance] instFintypeFactorsBaseChange

open WithZero

-- Counting at odd residue characteristic: `#(A(∅,2) ⊓ ker N) ≤ 2^(g-1) ≤ #E(F_v)[2] = #(im μ)`.
private lemma card_inf_ker_le_card_range_μ {v : HeightOneSpectrum (𝓞 F)}
    [DecidableEq F_[v]] (h2 : (2 : 𝓞 F) ∉ v.asIdeal) :
    Nat.card (𝕎[v].selmerGroupA 𝒪_[v] ∅ ⊓ (normM (W := 𝕎[v])).ker :
      Subgroup (Units.ModPow 𝕎[v].A 2)) ≤ Nat.card (μ (W := 𝕎[v])).range := by
  -- there is at least one factor
  have : Nonempty 𝕎[v].f.Factors := Polynomial.Factors.nonempty <|
    Polynomial.not_isUnit_of_natDegree_pos _ (by rw [natDegree_f]; lia)
  have h1 := W.two_mul_card_inf_ker_le h2
  rw [W.card_selmerGroupA_eq_two_pow h2, ← Nat.two_pow_pred_mul_two Nat.card_pos] at h1
  calc _ ≤ 2 ^ (Nat.card 𝕎[v].f.Factors - 1) := by lia
    _ ≤ Nat.card {q : 𝕎[v].f.Factors // (q : F_[v][X]).natDegree = 1} + 1 :=
        𝕎[v].two_pow_le_card_linear_factors
    _ = Nat.card {x : F_[v] // 𝕎[v].f.eval x = 0} + 1 := by
        rw [Nat.card_congr Polynomial.Factors.linearFactorsEquivRoots]
    _ = Nat.card (nsmulAddMonoidHom (α := 𝕎[v].Point) 2).ker :=
        𝕎[v].card_ker_nsmul_two.symm
    _ = Nat.card (μ (W := 𝕎[v])).range :=
        (W.card_range_μ_adicCompletion_of_two_notMem h2).symm

/-- **The image of the local descent map at an effectively good finite place** — odd residue
characteristic, `v`-integral coefficients, and `v(disc f) ≥ exp (-1)`, so in particular at
every good finite place — consists exactly of the unramified square classes with trivial
norm. The inclusion `⊇` is the local Hensel input of the reduction to the bad places: every
unramified class with trivial norm comes from a point.

It is proved by counting: `#(A(∅,2) ⊓ ker N) ≤ #A(∅,2)/2 = 2^(g-1)` for `g` factors of `f`
over `F_v` (`card_selmerGroupA_eq_two_pow`, resting on the `𝔾ₘ`-interface statement of
`EllipticCurves.Mathlib.FormalGroup`; the halving is by a non-square scalar class), while
`#(im μ) = #E(F_v)[2] ≥ 2^(g-1)` by counting `2`-torsion points coming from the linear
factors of `f`. -/
theorem selmerGroupA_inf_ker_normM_eq_range_μ {v : HeightOneSpectrum (𝓞 F)} [DecidableEq F_[v]]
    (h2 : (2 : 𝓞 F) ∉ v.asIdeal) (hW : W.IsIntegralAt (v.valuation F))
    (hd : exp (-1 : ℤ) ≤ v.valuation F W.f.discr) :
    𝕎[v].selmerGroupA 𝒪_[v] ∅ ⊓ (normM (W := 𝕎[v])).ker = (μ (W := 𝕎[v])).range := by
  have hle : (μ (W := 𝕎[v])).range ≤ 𝕎[v].selmerGroupA 𝒪_[v] ∅ ⊓ (normM (W := 𝕎[v])).ker :=
    le_inf (W.range_μ_le_selmerGroupA_empty_of_exp_neg_one_le_discr hW hd)
      range_μ_le_ker_normM
  have hfinA := W.finite_selmerGroupA_adicCompletionIntegers h2
  have hfinT : Finite (𝕎[v].selmerGroupA 𝒪_[v] ∅ ⊓ (normM (W := 𝕎[v])).ker :
      Subgroup (Units.ModPow 𝕎[v].A 2)) :=
    Finite.of_injective _ (Subgroup.inclusion_injective inf_le_left)
  exact (Subgroup.eq_of_le_of_card_ge hle (W.card_inf_ker_le_card_range_μ h2)).symm

/-- At an effectively good finite place — odd residue characteristic, `v`-integral
coefficients, and `v(disc f) ≥ exp (-1)` — the local condition follows from
`S`-unramifiedness for any `S` avoiding `v`, together with the norm condition: the image of
the local descent map is the group of unramified square classes with trivial norm. -/
theorem inf_le_localCondition_adicCompletion {v : HeightOneSpectrum (𝓞 F)} [DecidableEq F_[v]]
    {S : Set (HeightOneSpectrum (𝓞 F))} (hv : v ∉ S) (h2 : (2 : 𝓞 F) ∉ v.asIdeal)
    (hW : W.IsIntegralAt (v.valuation F)) (hd : exp (-1 : ℤ) ≤ v.valuation F W.f.discr) :
    W.selmerGroupA (𝓞 F) S ⊓ (normM (W := W)).ker ≤ W.localCondition F_[v] := by
  intro m hm
  rw [Subgroup.mem_inf] at hm
  rw [mem_localCondition_iff]
  apply (W.selmerGroupA_inf_ker_normM_eq_range_μ h2 hW hd).le
  rw [Subgroup.mem_inf]
  refine ⟨W.localRes_mem_selmerGroupA hv hm.1, ?_⟩
  rw [MonoidHom.mem_ker, W.normM_localRes, MonoidHom.mem_ker.mp hm.2, map_one]

open scoped Classical in
/-- **Upper bound for the 2-Selmer group**: over a number field, every 2-Selmer class is
unramified away from `W.discBadPrimes (𝓞 F)` and has trivial norm. Only the places where
`disc f` vanishes to order at least `2` or a coefficient has a pole enter: at every other
finite place — in any residue characteristic — the local descent image consists of
unramified classes. -/
theorem selmerGroup₂_le_selmerGroupA_inf_ker :
    W.selmerGroup₂ (𝓞 F) (fun v : InfinitePlace F ↦ v.Completion) ≤
      W.selmerGroupA (𝓞 F) (W.discBadPrimes (𝓞 F)) ⊓ (normM (W := W)).ker := by
  intro m hm
  obtain ⟨h1, h2, -⟩ := (W.mem_selmerGroup₂_iff (𝓞 F) _).mp hm
  refine Subgroup.mem_inf.mpr ⟨W.mem_selmerGroupA_of_forall_localRes fun v hv ↦ ?_,
    MonoidHom.mem_ker.mpr h1⟩
  exact W.range_μ_le_selmerGroupA_empty_of_exp_neg_one_le_discr
    (W.isIntegralAt_of_notMem_discBadPrimes (𝓞 F) hv)
    (W.exp_neg_one_le_valuation_discr_of_notMem_discBadPrimes (𝓞 F) hv)
    ((W.mem_localCondition_iff F_[v]).mp (h2 v))

open scoped Classical in
/-- **Reduction of the 2-Selmer group to the bad places**: over a number field, the 2-Selmer
group consists of the classes in `A(S,2) ∩ ker N` for `S = W.discBadPrimes (𝓞 F)` (a finite
group computable from the class groups and unit groups of the field factors, via
`EllipticCurves.Mathlib.SelmerGroup`) that satisfy the local conditions at the places in
`W.badPrimes₂ (𝓞 F)` — the places of `S` together with all even places — and at
the infinite places. An even place with `exp (-1) ≤ v(disc f)` contributes nothing to the
unramifiedness bound, but its local condition cannot be dropped: the local image there is
larger than the unramified classes with trivial norm, by the factor `(#𝔽_v)^(v(2))` of the
counting formula (`card_range_μ_adicCompletion`). -/
theorem selmerGroup₂_eq_badPrimes₂ :
    W.selmerGroup₂ (𝓞 F) (fun v : InfinitePlace F ↦ v.Completion) =
      W.selmerGroupA (𝓞 F) (W.discBadPrimes (𝓞 F)) ⊓ (normM (W := W)).ker
        ⊓ (⨅ v : W.badPrimes₂ (𝓞 F), W.localCondition F_[(v : HeightOneSpectrum (𝓞 F))])
        ⊓ ⨅ v : InfinitePlace F, W.localCondition v.Completion := by
  refine le_antisymm (le_inf (le_inf W.selmerGroup₂_le_selmerGroupA_inf_ker
    (le_iInf fun v m hm ↦ ((W.mem_selmerGroup₂_iff (𝓞 F) _).mp hm).2.1 v))
    (le_iInf fun v m hm ↦ ((W.mem_selmerGroup₂_iff (𝓞 F) _).mp hm).2.2 v)) fun m hm ↦ ?_
  simp only [Subgroup.mem_inf, Subgroup.mem_iInf] at hm
  obtain ⟨⟨⟨hA, h1⟩, h2⟩, h3⟩ := hm
  refine (W.mem_selmerGroup₂_iff (𝓞 F) _).mpr ⟨MonoidHom.mem_ker.mp h1, fun v ↦ ?_, h3⟩
  by_cases hv : v ∈ W.badPrimes₂ (𝓞 F)
  · exact h2 ⟨v, hv⟩
  · have hv' := W.notMem_discBadPrimes_of_notMem_badPrimes₂ (𝓞 F) hv
    exact W.inf_le_localCondition_adicCompletion hv'
      (W.two_notMem_asIdeal_of_notMem_badPrimes₂ (𝓞 F) hv)
      (W.isIntegralAt_of_notMem_discBadPrimes (𝓞 F) hv')
      (W.exp_neg_one_le_valuation_discr_of_notMem_discBadPrimes (𝓞 F) hv')
      (Subgroup.mem_inf.mpr ⟨hA, h1⟩)

open scoped Classical in
/-- The 2-Selmer group of an elliptic curve over a number field is finite. -/
theorem finite_selmerGroup₂
    [(p : W.f.Factors) → Finite (ClassGroup (W.ringOfIntegersFactor (𝓞 F) p))]
    [(p : W.f.Factors) → IsMulFG (W.ringOfIntegersFactor (𝓞 F) p)ˣ] :
    Finite (W.selmerGroup₂ (𝓞 F) (fun v : InfinitePlace F ↦ v.Completion)) := by
  have hle := W.selmerGroup₂_le_selmerGroupA_inf_ker.trans inf_le_left
  have := W.finite_selmerGroupA (𝓞 F) (W.discBadPrimes (𝓞 F)) (W.finite_discBadPrimes (𝓞 F))
  exact Finite.of_injective _ (Subgroup.inclusion_injective hle)

open Module in
/-- The everywhere-unramified `2`-Selmer group of a field factor of `W.A` has at most
`#(𝒪ˣ/(𝒪ˣ)²) = 2 ^ (rank + 1)` elements when the factor's ring of integers `𝒪` has trivial
class group, where `rank` is the unit rank of `𝒪`. -/
theorem card_selmerGroupFactor_empty_le (R : Type*) [CommRing R] [IsDedekindDomain R]
    [Algebra R F] [IsFractionRing R F] (p : W.f.Factors)
    [Subsingleton (ClassGroup (W.ringOfIntegersFactor R p))]
    [IsMulFG (W.ringOfIntegersFactor R p)ˣ] :
    Nat.card (W.selmerGroupFactor R ∅ p) ≤
      2 ^ (finrank ℤ (Additive (W.ringOfIntegersFactor R p)ˣ) + 1) := by
  have : CharZero (𝕃 p) := charZero_of_injective_algebraMap (algebraMap F (𝕃 p)).injective
  rw [selmerGroupFactor, selmerGroupAbove_empty, ← Units.card_modPow_two _ (by simp)]
  exact card_selmerGroup_empty_le (𝕃 p) 2

open Module in
open scoped Classical in
/-- **The Selmer group bound from trivial class groups**: if
`WeierstrassCurve.Affine.discBadPrimes` is empty (e.g. an integral model with squarefree
`disc f`, `WeierstrassCurve.Affine.discBadPrimes_eq_empty`), the class group of the ring of
integers of each field factor of the étale algebra is trivial, and `-1` is not a square in
`F`, then twice the order of the 2-Selmer group is bounded by `∏ 2 ^ (rank + 1)` over the
factors, where `rank` is the unit rank of the factor's ring of integers.

The factor `2` on the left comes from the norm condition: the class of `-1` is everywhere
unramified but has nontrivial norm class, so the kernel of the norm is at most half of the
unramified classes (`Subgroup.two_mul_card_inf_ker_le`); the right-hand side is
`#(𝒪ˣ/(𝒪ˣ)²) = 2 ^ (rank + 1)` for each factor (`Units.card_modPow_two`), which bounds the
factor's everywhere-unramified Selmer group by `IsDedekindDomain.card_selmerGroup_empty_le`
when the class group is trivial. -/
theorem two_mul_card_selmerGroup₂_le [Fintype W.f.Factors]
    [∀ p : W.f.Factors, Subsingleton (ClassGroup (W.ringOfIntegersFactor (𝓞 F) p))]
    [∀ p : W.f.Factors, IsMulFG (W.ringOfIntegersFactor (𝓞 F) p)ˣ]
    (hd : W.discBadPrimes (𝓞 F) = ∅) (h1 : ¬ IsSquare (-1 : F)) :
    2 * Nat.card (W.selmerGroup₂ (𝓞 F) (fun v : InfinitePlace F ↦ v.Completion)) ≤
      ∏ p : W.f.Factors,
        2 ^ (finrank ℤ (Additive (W.ringOfIntegersFactor (𝓞 F) p)ˣ) + 1) :=
  have : Finite (W.selmerGroupA (𝓞 F) ∅) :=
    W.finite_selmerGroupA (𝓞 F) ∅ Set.finite_empty
  have : Finite (W.selmerGroupA (𝓞 F) ∅ ⊓ (normM (W := W)).ker : Subgroup W.M) :=
    Finite.of_injective _ (Subgroup.inclusion_injective inf_le_left)
  calc 2 * Nat.card (W.selmerGroup₂ (𝓞 F) (fun v : InfinitePlace F ↦ v.Completion))
      ≤ 2 * Nat.card (W.selmerGroupA (𝓞 F) ∅ ⊓ (normM (W := W)).ker : Subgroup W.M) :=
        Nat.mul_le_mul_left 2 <|
          Subgroup.card_le_of_le (hd ▸ W.selmerGroup₂_le_selmerGroupA_inf_ker)
    _ ≤ Nat.card (W.selmerGroupA (𝓞 F) ∅) :=
        Subgroup.two_mul_card_inf_ker_le _ (W.neg_one_mem_selmerGroupA (𝓞 F) ∅)
          (W.normM_neg_one_ne_one h1)
    _ ≤ ∏ p : W.f.Factors, Nat.card (W.selmerGroupFactor (𝓞 F) ∅ p) :=
        W.card_selmerGroupA_le_prod (𝓞 F) ∅ Set.finite_empty
    _ ≤ _ := Finset.prod_le_prod fun p _ ↦ W.card_selmerGroupFactor_empty_le (𝓞 F) p

end NumberField

end WeierstrassCurve.Affine

end

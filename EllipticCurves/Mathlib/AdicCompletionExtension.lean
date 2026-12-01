/-
Copyright (c) 2025 Kevin Buzzard. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kevin Buzzard, Andrew Yang, Matthew Jasper, Michael Stoll
-/
module

public import EllipticCurves.Mathlib.Basic
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology

import Mathlib.RingTheory.AdicCompletion.Topology

/-!
# Extension of adic completions along an extension of Dedekind domains

Let `A` be a Dedekind domain with fraction field `K`, let `L/K` be a finite extension and
`B` a Dedekind domain with fraction field `L` extending `A` (e.g. the integral closure of
`A` in `L`), and let `w` be a height-one prime of `B` lying over the height-one prime `v`
of `A`. This file provides

* `IsDedekindDomain.HeightOneSpectrum.adicCompletionExtension`: the induced continuous ring
  homomorphism `K_v →+* L_w` of adic completions, with
  `IsDedekindDomain.HeightOneSpectrum.valued_adicCompletionExtension`: the valuation of `L_w`
  restricted along it is the valuation of `K_v` raised to the ramification index of `w` over `v`,
  and `IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegersExtension`, its restriction
  `𝒪_v →+* 𝒪_w` to the rings of integers, under which the maximal ideal contracts to the maximal
  ideal (`IsDedekindDomain.HeightOneSpectrum.comap_maximalIdeal_adicCompletionIntegersExtension`);
* `IsDedekindDomain.HeightOneSpectrum.valuation_maximalIdeal_adicCompletionIntegers`:
  the valuation associated to the height-one prime of the ring of integers `𝒪_v` (a discrete
  valuation ring) of a completion `K_v` is the valuation of the completion;
* `IsDedekindDomain.HeightOneSpectrum.card_quotient_maximalIdeal_pow_adicCompletionIntegers`:
  `𝒪_v ⧸ 𝔪 ^ e` has `#(A ⧸ v) ^ e` elements;
  `IsDedekindDomain.HeightOneSpectrum.span_singleton_algebraMap_eq_maximalIdeal_pow`: a nonzero
  `r : A` generates the power of `𝔪` given by the multiplicity of `v` in `(r)`; and
  `IsDedekindDomain.HeightOneSpectrum.residue_eq_residue_iff_valued_sub_le`: two integral
  elements of `K_v` have the same residue iff their difference has valuation at most `exp (-1)`;
* `IsDedekindDomain.HeightOneSpectrum.henselianLocalRing_adicCompletionIntegers` (and the instances
  leading up to it): the subspace topology on `𝒪_v` is the `𝔪`-adic topology
  (`IsDedekindDomain.HeightOneSpectrum.isAdic_maximalIdeal_adicCompletionIntegers`, via
  `IsDedekindDomain.HeightOneSpectrum.mem_maximalIdeal_pow_iff`), `𝒪_v` is complete, hence
  `𝔪`-adically complete, hence a Henselian local ring.

The completion-extension material is adapted from the FLT project
(https://github.com/ImperialCollegeLondon/FLT), file
`FLT/DedekindDomain/Completion/BaseChange.lean` by Kevin Buzzard, Andrew Yang and Matthew Jasper,
ported to build on Mathlib's `IsDedekindDomain.HeightOneSpectrum.valuation_liesOver` and
`IsDedekindDomain.HeightOneSpectrum.uniformContinuous_algebraMap_liesOver`.
-/

@[expose] public section

open Polynomial IsDedekindDomain WithZero

/-!
### General lemmas on valuations and local rings
-/

/-- A valuation `w` on the fraction field of a discrete valuation ring `A` whose ring of integers
is `A` and which takes the value `exp (-1)` at an irreducible element of `A` is the valuation
of the maximal ideal of `A`. -/
theorem Valuation.Integers.maximalIdeal_valuation_eq {A F : Type*} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Field F] [Algebra A F] [IsFractionRing A F]
    {w : Valuation F ℤᵐ⁰} (hw : w.Integers A) {π : A} (hπ : Irreducible π)
    (hwπ : w (algebraMap A F π) = exp (-1)) :
    (IsDiscreteValuationRing.maximalIdeal A).valuation F = w := by
  refine Valuation.ext fun x ↦ ?_
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A) x
  suffices h : ∀ y : A, (IsDiscreteValuationRing.maximalIdeal A).valuation F (algebraMap A F y) =
      w (algebraMap A F y) by
    rw [map_div₀, map_div₀, h, h]
  intro y
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hy hπ
  have hu : (IsDiscreteValuationRing.maximalIdeal A).intValuation u = 1 := by
    simp [IsDiscreteValuationRing.maximalIdeal]
  simp [HeightOneSpectrum.valuation_of_algebraMap, hu, hw.one_of_isUnit u.isUnit, hwπ,
    (IsDiscreteValuationRing.maximalIdeal A).intValuation_singleton hπ.ne_zero hπ.maximalIdeal_eq]

open scoped Topology in
theorem DenseRange.exists_valued_sub_lt_one {A Γ₀ ι : Type*} [Ring A]
    [LinearOrderedCommGroupWithZero Γ₀] [Valued A Γ₀] {f : ι → A} (hf : DenseRange f) (x : A) :
    ∃ s, Valued.v (x - f s) < 1 := by
  have hball : {y | Valued.v (y - x) < 1} ∈ 𝓝 x :=
    Valued.mem_nhds.mpr ⟨1, fun y hy ↦ by simpa using hy⟩
  obtain ⟨-, hy, s, rfl⟩ := mem_closure_iff_nhds.mp (hf x) _ hball
  exact ⟨s, by rwa [Valuation.map_sub_swap]⟩

/-- `Valued.isOpen_closedBall` with the radius given as a nonzero value `v z`. -/
theorem Valued.isOpen_setOf_le {R Γ₀ : Type*} [Ring R] [LinearOrderedCommGroupWithZero Γ₀]
    [Valued R Γ₀] {z : R} (hz : Valued.v z ≠ 0) : IsOpen {x : R | Valued.v x ≤ Valued.v z} := by
  simpa using Valued.isOpen_closedBall R (r := Valued.v.restrict z) (by simpa using hz)

/-- An element of `A` that is a square in a ring `L` in which `A` is integrally closed is a
square in `A`: its square roots are integral over `A`. -/
theorem IsIntegrallyClosedIn.isSquare_algebraMap_iff {A L : Type*} [CommRing A] [CommRing L]
    [Algebra A L] [IsIntegrallyClosedIn A L] {x : A} :
    IsSquare (algebraMap A L x) ↔ IsSquare x := by
  refine ⟨fun ⟨d, hd⟩ ↦ ?_, (·.map _)⟩
  obtain ⟨y, rfl⟩ := IsIntegrallyClosedIn.exists_algebraMap_eq_of_isIntegral_pow two_pos <|
    (sq d).trans hd.symm ▸ isIntegral_algebraMap
  exact ⟨y, IsIntegralClosure.algebraMap_injective A A L <| by rw [hd, map_mul]⟩

open IsLocalRing in
/-- A local ring with finite residue field in which `2` is a unit has a unit whose residue is not
a square: any lift of a non-square of the residue field, which has odd characteristic. -/
theorem IsLocalRing.exists_unit_not_isSquare_residue {A : Type*} [CommRing A] [IsLocalRing A]
    [Finite (ResidueField A)] (h2 : IsUnit (2 : A)) :
    ∃ u : Aˣ, ¬ IsSquare (residue A u) := by
  have h2' : (2 : ResidueField A) ≠ 0 := map_ofNat (residue A) 2 ▸ (h2.map (residue A)).ne_zero
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (ringChar_ne_two_of_two_ne_zero h2')
  obtain ⟨x, rfl⟩ := residue_surjective a
  have hx : IsUnit x := (residue_ne_zero_iff_isUnit x).mp fun h ↦ ha (h ▸ .zero)
  exact ⟨hx.unit, ha⟩

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R)

/-- The completion of a field of characteristic `0` has characteristic `0`. -/
instance instCharZeroAdicCompletion [CharZero K] : CharZero (v.adicCompletion K) :=
  charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective

/-- An irreducible element of the ring of integers of a completion has valuation `exp (-1)`. -/
theorem valued_irreducible_adicCompletionIntegers {π : v.adicCompletionIntegers K}
    (hπ : Irreducible π) :
    Valued.v (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) π) = exp (-1) := by
  have hgen : IsLocalRing.maximalIdeal (Valued.v : Valuation (v.adicCompletion K)
      ℤᵐ⁰).valuationSubring = Ideal.span {π} := hπ.maximalIdeal_eq
  have huni := Valuation.isUniformizer_of_maximalIdeal_eq_span
    (v := (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)) hgen
  rwa [Valuation.IsUniformizer.iff,
    Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective
      (v.valuedAdicCompletion_surjective K)] at huni

/-- The valuation associated to the maximal ideal of the ring of integers of an adic
completion is the valuation of the completion. -/
theorem valuation_maximalIdeal_adicCompletionIntegers (x : v.adicCompletion K) :
    (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation
      (v.adicCompletion K) x = Valued.v x := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers K)
  exact congr($((Valuation.valuationSubring.integers _).maximalIdeal_valuation_eq hπ
    (v.valued_irreducible_adicCompletionIntegers hπ)) x)

/-- An element of the ring of integers of a completion of valuation `exp (-e)` generates the
`e`-th power of the maximal ideal. -/
theorem span_singleton_eq_maximalIdeal_pow {x : v.adicCompletionIntegers K} {e : ℕ}
    (hx : Valued.v (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) x) =
      exp (-(e : ℤ))) :
    Ideal.span {x} = IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ e := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at hx
    exact absurd hx.symm exp_ne_zero
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers K)
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx0 hπ
  have hu2 : Valued.v (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)
      (u : v.adicCompletionIntegers K)) = 1 :=
    (Valuation.valuationSubring.integers (v := Valued.v)).valuation_unit u
  have hval : Valued.v (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)
      (↑u * π ^ n)) = exp (-(n : ℤ)) := by
    rw [map_mul, map_mul, hu2, one_mul, map_pow, map_pow,
      v.valued_irreducible_adicCompletionIntegers hπ, ← exp_nsmul]
    simp
  rw [hval, exp_inj, neg_inj, Int.natCast_inj] at hx
  subst hx
  rw [Ideal.span_singleton_eq_span_singleton.mpr (associated_unit_mul_left _ _ u.isUnit),
    ← Ideal.span_singleton_pow, hπ.maximalIdeal_eq]

/-- A generator of the `e`-th power of the maximal ideal of the ring of integers of a completion
has valuation `exp (-e)`. -/
theorem valued_of_span_singleton_eq_maximalIdeal_pow {x : v.adicCompletionIntegers K} {e : ℕ}
    (hx : Ideal.span {x} = IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ e) :
    Valued.v (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) x) =
      exp (-(e : ℤ)) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers K)
  have hπe : Valued.v (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) (π ^ e)) =
      exp (-(e : ℤ)) := by
    rw [map_pow, map_pow, v.valued_irreducible_adicCompletionIntegers hπ, ← exp_nsmul]
    simp
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp
    (hx.trans (span_singleton_eq_maximalIdeal_pow v hπe).symm)
  have hu1 : Valued.v (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)
      (u : v.adicCompletionIntegers K)) = 1 :=
    (Valuation.valuationSubring.integers (v := Valued.v)).valuation_unit u
  rwa [← hu, map_mul, map_mul, hu1, mul_one] at hπe

/-- A nonzero element `r` of `R` generates the `n`-th power of the maximal ideal of the ring of
integers of the completion at `v`, where `n` is the multiplicity of `v` in `(r)`. -/
theorem span_singleton_algebraMap_eq_maximalIdeal_pow {r : R} (hr : r ≠ 0) :
    Ideal.span {algebraMap R (v.adicCompletionIntegers K) r} =
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^
        (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {r})).factors := by
  refine v.span_singleton_eq_maximalIdeal_pow ((v.valuedAdicCompletion_eq_valuation r).trans ?_)
  rw [v.valuation_of_algebraMap, v.intValuation_if_neg hr]

/-- Any element of the ring of integers of the completion is congruent to an element of `R`
modulo the maximal ideal. -/
theorem exists_valued_sub_lt_one (x : v.adicCompletionIntegers K) :
    ∃ a : R, Valued.v ((x : v.adicCompletion K) - algebraMap R (v.adicCompletion K) a) < 1 := by
  obtain ⟨z, hz⟩ := (denseRange_algebraMap (K := K) v).exists_valued_sub_lt_one x.val
  have hz1 : v.valuation K z ≤ 1 := by
    simpa [algebraMap_adicCompletion] using Valuation.map_sub_le _ x.prop hz.le
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hz1 1
  refine ⟨a, sub_add_sub_cancel _ (algebraMap K (v.adicCompletion K) z) _ ▸
    Valuation.map_add_lt _ hz ?_⟩
  rw [IsScalarTower.algebraMap_apply R K (v.adicCompletion K), ← map_sub]
  refine (v.valuedAdicCompletion_eq_valuation' _).trans_lt ?_
  rwa [Valuation.map_sub_swap, Units.val_one] at ha

/-- The residue field of `v` maps isomorphically onto the residue field of the ring of
integers of the completion at `v`. -/
noncomputable def residueFieldEquivAdicCompletionIntegers :
    (R ⧸ v.asIdeal) ≃+*
      (v.adicCompletionIntegers K ⧸ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) := by
  refine RingEquiv.ofBijective (Ideal.quotientMap (IsLocalRing.maximalIdeal _)
    (algebraMap R (v.adicCompletionIntegers K))
    (le_of_eq (v.comap_maximalIdeal_adicCompletionIntegers (K := K)).symm)) ⟨?_, ?_⟩
  · exact Ideal.quotientMap_injective'
      (le_of_eq (v.comap_maximalIdeal_adicCompletionIntegers (K := K)))
  · intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, ha⟩ := v.exists_valued_sub_lt_one (K := K) x
    refine ⟨Ideal.Quotient.mk _ a, ?_⟩
    rw [Ideal.quotientMap_mk]
    refine (Ideal.Quotient.eq).mpr ?_
    refine (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (v.adicCompletion K)
      ℤᵐ⁰))).mpr ?_
    rw [show ((algebraMap R (v.adicCompletionIntegers K) a - x : v.adicCompletionIntegers K) :
      v.adicCompletion K) = algebraMap R (v.adicCompletion K) a - (x : v.adicCompletion K)
      from rfl, Valuation.map_sub_swap]
    exact ha

/-- `IsDedekindDomain.HeightOneSpectrum.residueFieldEquivAdicCompletionIntegers` sends the class of
`a : R` to the residue of the image of `a` in `𝒪_v`. -/
@[simp] lemma residueFieldEquivAdicCompletionIntegers_mk (a : R) :
    v.residueFieldEquivAdicCompletionIntegers (K := K) (Ideal.Quotient.mk v.asIdeal a) =
      IsLocalRing.residue (v.adicCompletionIntegers K)
          (algebraMap R (v.adicCompletionIntegers K) a) := by
  change Ideal.quotientMap (IsLocalRing.maximalIdeal _)
    (algebraMap R (v.adicCompletionIntegers K))
    (le_of_eq (v.comap_maximalIdeal_adicCompletionIntegers (K := K)).symm)
    (Ideal.Quotient.mk v.asIdeal a) = _
  exact Ideal.quotientMap_mk

/-- The quotient of the ring of integers of the completion of `K` at `v` by the `e`-th power of
its maximal ideal has `#(R ⧸ v) ^ e` elements. -/
theorem card_quotient_maximalIdeal_pow_adicCompletionIntegers (e : ℕ) :
    Nat.card (v.adicCompletionIntegers K ⧸
        IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ e) =
      Nat.card (R ⧸ v.asIdeal) ^ e := by
  rw [← Submodule.cardQuot_apply, cardQuot_pow_of_prime (IsDiscreteValuationRing.not_a_field _),
    Submodule.cardQuot_apply,
    ← Nat.card_congr (v.residueFieldEquivAdicCompletionIntegers (K := K)).toEquiv]

/-- The residue field of the ring of integers of the completion at `v` is finite when the residue
field of `v` is. -/
instance finite_residueField_adicCompletionIntegers [Finite (R ⧸ v.asIdeal)] :
    Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
  .of_equiv _ (v.residueFieldEquivAdicCompletionIntegers (K := K)).toEquiv

/-- At a place of odd residue characteristic, the ring of integers of the completion has a
unit that is not a square in the completion: any lift of a non-square of the residue
field. -/
theorem exists_unit_not_isSquare [Finite (R ⧸ v.asIdeal)] (hv2 : (2 : R) ∉ v.asIdeal) :
    ∃ c : (v.adicCompletionIntegers K)ˣ,
      ¬ IsSquare (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)
        (c : v.adicCompletionIntegers K)) := by
  have h2 : IsUnit (2 : v.adicCompletionIntegers K) := by
    rwa [← IsLocalRing.notMem_maximalIdeal, ← map_ofNat (algebraMap R _) 2, ← Ideal.mem_comap,
      v.comap_maximalIdeal_adicCompletionIntegers]
  obtain ⟨u, hu⟩ := IsLocalRing.exists_unit_not_isSquare_residue h2
  exact ⟨u, fun h ↦ hu ((IsIntegrallyClosedIn.isSquare_algebraMap_iff.mp h).map _)⟩

/-- The `n`-th power of an irreducible element of the ring of integers of a completion has
valuation `exp (-n)`. -/
theorem valued_irreducible_pow_adicCompletionIntegers {π : v.adicCompletionIntegers K}
    (hπ : Irreducible π) (n : ℕ) :
    Valued.v (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) (π ^ n)) =
      exp (-(n : ℤ)) := by
  rw [map_pow, map_pow, v.valued_irreducible_adicCompletionIntegers hπ, ← exp_nsmul]
  simp

/-- An element of `𝒪_v` lies in the `n`-th power of the maximal ideal exactly when its
valuation is at most `exp (-n)`. -/
theorem mem_maximalIdeal_pow_iff {x : v.adicCompletionIntegers K} {n : ℕ} :
    x ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n ↔
      Valued.v (x : v.adicCompletion K) ≤ exp (-(n : ℤ)) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers K)
  have hπn := v.valued_irreducible_pow_adicCompletionIntegers hπ n
  rw [← span_singleton_eq_maximalIdeal_pow v hπn, Ideal.mem_span_singleton]
  have hint := Valuation.valuationSubring.integers (v := (Valued.v : Valuation
    (v.adicCompletion K) ℤᵐ⁰))
  exact ⟨fun h ↦ (hint.le_of_dvd h).trans hπn.le, fun h ↦ hint.dvd_of_le (h.trans_eq hπn.symm)⟩

/-- An element of `𝒪_v` divides the `n`-th power of a uniformizer exactly when its valuation is
at least `exp (-n)`. -/
theorem dvd_irreducible_pow_iff {π x : v.adicCompletionIntegers K} (hπ : Irreducible π) {n : ℕ} :
    x ∣ π ^ n ↔ exp (-(n : ℤ)) ≤ Valued.v (x : v.adicCompletion K) := by
  have hπn := v.valued_irreducible_pow_adicCompletionIntegers hπ n
  have hint := Valuation.valuationSubring.integers (v := (Valued.v : Valuation
    (v.adicCompletion K) ℤᵐ⁰))
  exact ⟨fun h ↦ hπn.ge.trans (hint.le_of_dvd h), fun h ↦ hint.dvd_of_le (hπn.le.trans h)⟩

variable {v} in
open IsLocalRing in
/-- Two integral elements of `K_v` have the same residue exactly when they are congruent
modulo the maximal ideal, i.e. when their difference has valuation at most `exp (-1)`. -/
theorem residue_eq_residue_iff_valued_sub_le {a b : v.adicCompletion K} (ha : Valued.v a ≤ 1)
    (hb : Valued.v b ≤ 1) :
    residue (v.adicCompletionIntegers K) ⟨a, ha⟩ = residue (v.adicCompletionIntegers K) ⟨b, hb⟩ ↔
      Valued.v (a - b) ≤ exp (-1 : ℤ) := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, ← pow_one (maximalIdeal _),
    mem_maximalIdeal_pow_iff]
  rfl

/-- An element of `R` lies in `v ^ n` exactly when its image in `𝒪_v` lies in `𝔪 ^ n`:
passing to the completion changes neither the valuation nor the `v`-adic filtration of `R`. -/
theorem algebraMap_mem_maximalIdeal_pow_iff {r : R} {n : ℕ} :
    algebraMap R (v.adicCompletionIntegers K) r ∈
        IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n ↔ r ∈ v.asIdeal ^ n := by
  rw [mem_maximalIdeal_pow_iff, algebraMap_adicCompletionIntegers_apply,
    valuedAdicCompletion_eq_valuation', valuation_of_algebraMap, intValuation_le_pow_iff_mem]

instance isTopologicalRing_adicCompletionIntegers :
    IsTopologicalRing (v.adicCompletionIntegers K) :=
  inferInstanceAs (IsTopologicalRing
    (Valued.v (R := v.adicCompletion K)).valuationSubring.toSubring)

/-- The subspace topology on the ring of integers `𝒪_v` of an adic completion is the
`𝔪`-adic topology of its maximal ideal. -/
theorem isAdic_maximalIdeal_adicCompletionIntegers :
    IsAdic (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) := by
  rw [isAdic_iff]
  refine ⟨fun n ↦ ?_, fun s hs ↦ ?_⟩
  · obtain ⟨z, hz⟩ := v.valuedAdicCompletion_surjective K (exp (-(n : ℤ)))
    convert (Valued.isOpen_setOf_le (hz ▸ exp_ne_zero)).preimage continuous_subtypeVal using 1
    ext x
    exact hz ▸ v.mem_maximalIdeal_pow_iff
  · obtain ⟨t, ht, hts⟩ := mem_nhds_subtype _ _ _ |>.mp hs
    obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.mp (by simpa using ht)
    obtain ⟨k, hk⟩ := exists_exp_neg_natCast_lt
      (MonoidWithZeroHom.ValueGroup₀.embedding_unit_ne_zero γ)
    refine ⟨k, fun x hx ↦ hts <| hγ <| (Valuation.restrict_lt_iff_lt_embedding _).mpr ?_⟩
    exact (v.mem_maximalIdeal_pow_iff.mp hx).trans_lt hk

instance completeSpace_adicCompletionIntegers : CompleteSpace (v.adicCompletionIntegers K) :=
  (Valued.isClosed_valuationSubring (v.adicCompletion K)).completeSpace_coe

instance isUniformAddGroup_adicCompletionIntegers :
    IsUniformAddGroup (v.adicCompletionIntegers K) :=
  ((Valued.v (R := v.adicCompletion K)).valuationSubring.toSubring.toAddSubgroup).isUniformAddGroup

instance isAdicComplete_adicCompletionIntegers :
    IsAdicComplete (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))
      (v.adicCompletionIntegers K) :=
  (v.isAdic_maximalIdeal_adicCompletionIntegers (K := K)).isAdicComplete_iff.mpr
    ⟨inferInstance, inferInstance⟩

instance henselianLocalRing_adicCompletionIntegers :
    HenselianLocalRing (v.adicCompletionIntegers K) where
  is_henselian f hf a₀ h₁ h₂ :=
    (IsAdicComplete.henselianRing _
      (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))).is_henselian f hf a₀ h₁ (h₂.map _)

/-- Any height-one prime `P` of the valuation ring `𝒪_v` (necessarily its maximal ideal)
induces on `K` the valuation `v` itself. -/
theorem valuation_adicCompletion_algebraMap (v : HeightOneSpectrum R)
    (P : HeightOneSpectrum (v.adicCompletionIntegers K)) (z : K) :
    P.valuation (v.adicCompletion K) (algebraMap K (v.adicCompletion K) z) =
      v.valuation K z := by
  rw [P.eq_maximalIdeal, valuation_maximalIdeal_adicCompletionIntegers]
  exact v.valuedAdicCompletion_eq_valuation' z

end IsDedekindDomain.HeightOneSpectrum

namespace IsDedekindDomain.HeightOneSpectrum

-- The valuation of the completion of `K` at a height one prime is continuous.
open WithZeroTopology in
private theorem continuous_valuedCompletion {R : Type*} [CommRing R] [IsDedekindDomain R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R) :
    Continuous (Valued.v : Valuation (v.valuation K).Completion ℤᵐ⁰) :=
  Valued.continuous_valuation_of_surjective <|
    Valued.valuedCompletion_surjective_iff.mpr <| .of_comp (v.valuation_surjective K)

section Extension

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {B : Type*} [CommRing B] [IsDedekindDomain B] [Algebra R B] [Module.IsTorsionFree R B]
  {L : Type*} [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
  [Algebra B L] [IsFractionRing B L] [IsScalarTower R B L]
  (v : HeightOneSpectrum R) (w : HeightOneSpectrum B) [w.asIdeal.LiesOver v.asIdeal]

variable (K L)

/-- The extension of adic completions along `w ∣ v`: the ring homomorphism `K_v →+* L_w`
extending `K → L` continuously. Adapted from the FLT project
(`FLT.DedekindDomain.Completion.BaseChange`, by Kevin Buzzard, Andrew Yang, Matthew Jasper). -/
noncomputable def adicCompletionExtension : v.adicCompletion K →+* w.adicCompletion L :=
  (adicCompletion.equiv L w).symm.toRingHom.comp <|
    (UniformSpace.Completion.mapRingHom
      (algebraMap (WithVal (v.valuation K)) (WithVal (w.valuation L)))
      (uniformContinuous_algebraMap_liesOver (K := K) (L := L) v w).continuous).comp
      (adicCompletion.equiv K v).toRingHom

/-- The completion of `x : K_v` under `IsDedekindDomain.HeightOneSpectrum.adicCompletionExtension`
is the base change of its underlying element of the completion of `WithVal (v.valuation K)`. -/
lemma toCompletion_adicCompletionExtension (x : v.adicCompletion K) :
    (adicCompletionExtension K L v w x).toCompletion =
      UniformSpace.Completion.mapRingHom
        (algebraMap (WithVal (v.valuation K)) (WithVal (w.valuation L)))
        (uniformContinuous_algebraMap_liesOver (K := K) (L := L) v w).continuous x.toCompletion :=
  rfl

/-- The square with sides `K → K_v → L_w` and `K → L → L_w` commutes. -/
lemma adicCompletionExtension_coe (x : K) :
    adicCompletionExtension K L v w (x : v.adicCompletion K) =
      (algebraMap K L x : w.adicCompletion L) := by
  apply adicCompletion.ext
  rw [toCompletion_adicCompletionExtension, show (↑x : v.adicCompletion K).toCompletion =
      ((WithVal.equiv (v.valuation K)).symm x : (v.valuation K).Completion) from rfl,
    UniformSpace.Completion.mapRingHom_coe]
  rfl

lemma adicCompletionExtension_coe' (a : WithVal (v.valuation K)) :
    adicCompletionExtension K L v w ↑a =
      ↑(algebraMap (WithVal (v.valuation K)) (WithVal (w.valuation L)) a) := by
  apply adicCompletion.ext
  rw [toCompletion_adicCompletionExtension, show (↑a : v.adicCompletion K).toCompletion =
      (a : (v.valuation K).Completion) from rfl, UniformSpace.Completion.mapRingHom_coe]

open WithZeroTopology in
/-- The valuation on `L_w` restricted along `K_v → L_w` is the valuation on `K_v` raised to the
ramification index of `w` over `v`. Adapted from
`IsDedekindDomain.HeightOneSpectrum.Extension.valued_adicCompletionSemialgHom` in the FLT project
(Buzzard, Yang, Jasper). -/
lemma valued_adicCompletionExtension (x : v.adicCompletion K) :
    Valued.v (adicCompletionExtension K L v w x) =
      Valued.v x ^ w.asIdeal.ramificationIdx R := by
  rw [← adicCompletion.valued_toCompletion_apply, toCompletion_adicCompletionExtension,
    ← adicCompletion.valued_toCompletion_apply]
  induction x.toCompletion using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq ((continuous_valuedCompletion w).comp
      UniformSpace.Completion.continuous_map) ((continuous_valuedCompletion v).pow _)
  | ih a =>
    rw [UniformSpace.Completion.mapRingHom_coe, Valued.valuedCompletion_apply,
      Valued.valuedCompletion_apply]
    exact (valuation_liesOver L v w (WithVal.equiv (v.valuation K) a)).symm

lemma adicCompletionExtension_mem_adicCompletionIntegers (x : v.adicCompletionIntegers K) :
    adicCompletionExtension K L v w (x : v.adicCompletion K) ∈ w.adicCompletionIntegers L := by
  rw [mem_adicCompletionIntegers, valued_adicCompletionExtension]
  exact pow_le_one' x.prop _

/-- The restriction of `IsDedekindDomain.HeightOneSpectrum.adicCompletionExtension` to the rings of
integers. -/
noncomputable def adicCompletionIntegersExtension :
    v.adicCompletionIntegers K →+* w.adicCompletionIntegers L :=
  ((adicCompletionExtension K L v w).comp
    (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K))).codRestrict
      (w.adicCompletionIntegers L).toSubring
      fun x ↦ adicCompletionExtension_mem_adicCompletionIntegers K L v w x

lemma algebraMap_adicCompletionIntegersExtension (x : v.adicCompletionIntegers K) :
    (adicCompletionIntegersExtension K L v w x : w.adicCompletion L) =
      adicCompletionExtension K L v w (x : v.adicCompletion K) :=
  rfl

/-- The maximal ideal of the ring of integers of `L_w` contracts to the maximal ideal
of the ring of integers of `K_v`. -/
lemma comap_maximalIdeal_adicCompletionIntegersExtension :
    (IsLocalRing.maximalIdeal (w.adicCompletionIntegers L)).comap
        (adicCompletionIntegersExtension K L v w) =
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) := by
  ext x
  rw [Ideal.mem_comap]
  refine (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (w.adicCompletion L)
    (WithZero (Multiplicative ℤ))))).trans <| Iff.trans ?_
      (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (v.adicCompletion K)
        (WithZero (Multiplicative ℤ))))).symm
  rw [algebraMap_adicCompletionIntegersExtension K L v w, valued_adicCompletionExtension]
  exact pow_lt_one_iff (Ideal.ramificationIdx_pos_of_isDedekindDomain' w.asIdeal v.ne_bot).ne'

end Extension

end IsDedekindDomain.HeightOneSpectrum

end

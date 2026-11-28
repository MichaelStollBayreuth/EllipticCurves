/-
Copyright (c) 2026 Andrew Yang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew Yang
-/
module

public import Mathlib

/-!
# Finite algebras over Henselian local rings (vendored from FLT)

This file is vendored (with light adaptation: single file, no module system) from the FLT
project, https://github.com/ImperialCollegeLondon/FLT, files
`FLT/HenselianLocalRing/{Stuff, Finite}.lean`, by Andrew Yang. The third file of that
development, `EtaleDecomposition.lean`, is in Mathlib (`Mathlib.RingTheory.Etale.QuasiFinite`).

Main results (Stacks project, tag 04GH):

* `HenselianLocalRing.exists_completeOrthogonalIdempotents_forall_isLocalRing`:
  a finite algebra over a Henselian local ring is a product of local rings.
* `HenselianLocalRing.of_finite`: a finite local algebra over a Henselian local ring is
  Henselian.
-/

@[expose] public section

/-! ### From `FLT/HenselianLocalRing/Stuff.lean` -/

/-! # Helper lemmas for finite extensions of henselian local is henselian -/


open TensorProduct

attribute [local instance] RingHom.ker_isPrime

open scoped nonZeroDivisors

attribute [ext high] Ideal.Quotient.algHom_ext

instance IsIdempotentElem.Corner.algebra
    {R S : Type*} [CommSemiring R] [Semiring S] [Algebra R S]
    {e : S} (he : IsIdempotentElem e) : Algebra R he.Corner where
  smul r x := ⟨r • x.val, by
    simp [he, Subsemigroup.mem_corner_iff, (Subsemigroup.mem_corner_iff he).mp x.prop]⟩
  algebraMap :=
  { toFun r := ⟨r • e, by simp [he, Subsemigroup.mem_corner_iff, he.eq]⟩
    map_one' := Subtype.ext (one_smul _ _)
    map_mul' a b := Subtype.ext <| show (a * b) • e = (a • e) * (b • e) by
      simp [he.eq, ← mul_smul, mul_comm]
    map_zero' := Subtype.ext (zero_smul _ _)
    map_add' a b := Subtype.ext (add_smul _ _ _) }
  commutes' r x := Subtype.ext (show r • e * x.val = x.val * r • e by
    simp [(Subsemigroup.mem_corner_iff he).mp x.prop])
  smul_def' r x := Subtype.ext (show r • x.val = (r • e) * x.val by
    simp [(Subsemigroup.mem_corner_iff he).mp x.prop])

instance {R R' S : Type*} [CommSemiring R] [CommSemiring R'] [Semiring S] [Algebra R S]
    [Algebra R R'] [Algebra R' S] [IsScalarTower R R' S]
    {e : S} (he : IsIdempotentElem e) : IsScalarTower R R' he.Corner :=
  .of_algebraMap_eq fun _ ↦ Subtype.ext (IsScalarTower.algebraMap_smul _ _ _).symm

lemma IsIdempotentElem.toCorner_surjective
    {R : Type*} [CommSemiring R] {e : R} (he : IsIdempotentElem e) :
    Function.Surjective (algebraMap R he.Corner) :=
  fun x ↦ ⟨x.val, Subtype.ext ((Subsemigroup.mem_corner_iff he).mp x.prop).2⟩

lemma IsIdempotentElem.ker_toCorner
    {R : Type*} [CommRing R] {e : R} (he : IsIdempotentElem e) :
    RingHom.ker (algebraMap R he.Corner) = Ideal.span {1 - e} := by
  apply le_antisymm
  · intro x hx
    refine Ideal.mem_span_singleton.mpr ⟨x, ?_⟩
    simp [show x * e = 0 from congr($(hx).val), sub_mul, mul_comm e]
  · simpa [Ideal.span_le, sub_eq_zero, -FaithfulSMul.ker_algebraMap_eq_bot] using!
      Subtype.ext he.eq.symm

lemma Ideal.isRadical_ker {R S : Type*} [CommRing R] [CommRing S] [IsReduced S] (f : R →+* S) :
    (RingHom.ker f).IsRadical := by
  simpa [IsRadical, le_iff_mem_imp_mem, Ideal.mem_radical_iff] using
    fun _ _ ↦ eq_zero_of_pow_eq_zero

lemma Ideal.IsRadical.pow_mem_iff {R : Type*} [CommRing R] {I : Ideal R} (hI : I.IsRadical)
    {x : R} {n : ℕ} (hn : n ≠ 0) :
    x ^ n ∈ I ↔ x ∈ I :=
  ⟨fun h ↦ hI ⟨_, h⟩, (Ideal.pow_mem_of_mem _ · _ hn.bot_lt)⟩

lemma Algebra.FormallyUnramified.isField_of_isLocalRing
    (R S : Type*) [Field R] [CommRing S] [Algebra R S]
    [Algebra.EssFiniteType R S] [Algebra.FormallyUnramified R S] [IsLocalRing S] : IsField S :=
  have := finite_of_free R S
  have := IsArtinianRing.of_finite R S
  have := isReduced_of_field R S
  IsArtinianRing.isField_of_isReduced_of_isLocalRing _

/-! ### From `FLT/HenselianLocalRing/Finite.lean` -/

/-! # Finite extensions of henselian local rings are products of henselian local rings -/


open Polynomial TensorProduct

open IsLocalRing

universe u

variable {R : Type*} [CommRing R] [HenselianLocalRing R]

local notation "𝓀[" R "]" => ResidueField R
local notation "𝓂[" R "]" => maximalIdeal R

open Polynomial TensorProduct KaehlerDifferential

open nonZeroDivisors

attribute [ext high] Ideal.Quotient.algHom_ext

lemma Ideal.isMaximal_of_isMaximal_under_of_formallyUnramified
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.EssFiniteType R S] [Algebra.FormallyUnramified R S]
    (I : Ideal S) [I.IsPrime] (hI : (I.under R).IsMaximal) : I.IsMaximal := by
  let Q := I.under R
  obtain ⟨J, hJ, hIJ⟩ := Ideal.exists_le_maximal I (Ideal.IsPrime.ne_top inferInstance)
  have : J.LiesOver Q := ⟨Ideal.IsMaximal.eq_of_le hI (Ideal.IsPrime.ne_top inferInstance)
    (Ideal.comap_mono hIJ)⟩
  suffices J ≤ I from this.antisymm hIJ ▸ hJ
  refine ((PrimeSpectrum.primesOverOrderIsoFiber R S Q).le_iff_le
    (x := ⟨J, inferInstance, inferInstance⟩)
    (y := ⟨I, inferInstance, inferInstance⟩)).mp ?_
  let : Module.Free Q.ResidueField (Q.ResidueField ⊗[R] S) := .of_divisionRing ..
  have := Algebra.FormallyUnramified.finite_of_free Q.ResidueField (Q.ResidueField ⊗[R] S)
  have : IsArtinianRing (Q.ResidueField ⊗[R] S) := .of_finite Q.ResidueField _
  rw [← PrimeSpectrum.asIdeal_le_asIdeal]
  refine (Ideal.IsMaximal.eq_of_le (Ideal.IsPrime.isMaximal' (R := Q.ResidueField ⊗[R] S)
    inferInstance) (Ideal.IsPrime.ne_top inferInstance) ?_).ge
  rwa [PrimeSpectrum.asIdeal_le_asIdeal, OrderIso.le_iff_le]

/-- **Hensel's lemma** for a standard étale pair `P` over a Henselian local ring `R`: a point of
`P` over the residue field lifts to a point of `P` over `R` (by the residue-field form of
`HenselianLocalRing.TFAE`). -/
lemma StandardEtalePair.exists_hasMap_residue_eq (P : StandardEtalePair R) {x : ResidueField R}
    (hx : P.HasMap x) :
    ∃ y : R, P.HasMap y ∧ residue R y = x := by
  have H := ((HenselianLocalRing.TFAE R).out 1 2).mp ‹_›
  obtain ⟨y, hy, rfl⟩ := H P.f P.monic_f x hx.1 hx.isUnit_derivative_f.ne_zero
  refine ⟨y, ⟨hy, (residue_ne_zero_iff_isUnit _).mp ?_⟩, rfl⟩
  rw [← ResidueField.algebraMap_eq, ← aeval_algebraMap_apply]
  exact hx.2.ne_zero

lemma HenselianLocalRing.exists_lift_of_isStandardEtale {S : Type*} [CommRing S] [Algebra R S]
    [Algebra.IsStandardEtale R S] (f : S →ₐ[R] ResidueField R) :
    ∃ g : S →ₐ[R] R, f = (IsScalarTower.toAlgHom _ _ _).comp g := by
  obtain ⟨P⟩ := Algebra.IsStandardEtale.nonempty_standardEtalePresentation (R := R) (S := S)
  obtain ⟨y, hy, hyx⟩ := P.exists_hasMap_residue_eq (P.hasMap.map f)
  exact ⟨(P.lift y hy).comp P.equivRing.toAlgHom, P.hom_ext (by simpa using hyx.symm)⟩

attribute [local instance] Localization.AtPrime.algebraOfLiesOver in
lemma HenselianLocalRing.exists_lift_of_to_ResidueField
    {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [Algebra.Etale R A]
    [HenselianLocalRing R] (f : A →ₐ[R] ResidueField R) :
    ∃ (g : A →ₐ[R] R), f = (IsScalarTower.toAlgHom _ _ _).comp g := by
  obtain ⟨r, hr, _⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := R) (RingHom.ker f.toRingHom)
  obtain ⟨g, hg⟩ := exists_lift_of_isStandardEtale
    (IsLocalization.Away.liftAlgHom (S := Localization.Away r) r (isUnit_iff_ne_zero.mpr hr))
  refine ⟨g.comp (IsScalarTower.toAlgHom R A _), AlgHom.ext fun a ↦ ?_⟩
  simpa using congr($hg (algebraMap A (Localization.Away r) a))

theorem IsIdempotentElem.eq_zero_of_mem_jacobson {R : Type*} [CommRing R] {e : R}
    (he : IsIdempotentElem e) (h : e ∈ Ring.jacobson R) : e = 0 :=
  (Ideal.isUnit_of_sub_one_mem_jacobson (1 - e) (by simpa)).mul_right_eq_zero.mp
    (by simp [sub_mul, he.eq])

theorem CompleteOrthogonalIdempotents.comp_castSucc_of_last_eq_zero {R : Type*} [Semiring R]
    {n : ℕ} {e : Fin (n + 1) → R} (he : CompleteOrthogonalIdempotents e) (h : e (.last n) = 0) :
    CompleteOrthogonalIdempotents (e ∘ Fin.castSucc) :=
  ⟨he.toOrthogonalIdempotents.embedding Fin.castSuccEmb,
    by simpa [Fin.sum_univ_castSucc, h] using he.complete⟩

/-- The corner `e R e` of a commutative ring at an idempotent `e` is local when some prime `Q`
omits `e` and every maximal ideal omitting `e` equals `Q`: the corner is isomorphic to
`R ⧸ (1 - e)`, whose maximal ideals are the images of the maximal ideals of `R` that omit `e`. -/
theorem IsIdempotentElem.isLocalRing_corner {R : Type*} [CommRing R] {e : R}
    (he : IsIdempotentElem e) {Q : Ideal R} [Q.IsPrime] (heQ : e ∉ Q)
    (h : ∀ M : Ideal R, M.IsMaximal → e ∉ M → M = Q) : IsLocalRing he.Corner := by
  have h1e : 1 - e ∈ Q := (‹Q.IsPrime›.mem_or_mem (by simp [mul_sub, he.eq])).resolve_left heQ
  obtain ⟨M, hM, hQM⟩ := Q.exists_le_maximal Ideal.IsPrime.ne_top'
  have hQ : Q.IsMaximal := h M hM (fun heM ↦ hM.ne_top
    ((Ideal.eq_top_iff_one _).mpr (by simpa using add_mem heM (hQM h1e)))) ▸ hM
  have hker : RingHom.ker (algebraMap R he.Corner) ≤ Q := by
    rwa [he.ker_toCorner, Ideal.span_singleton_le_iff_mem]
  refine .of_unique_max_ideal ⟨_, hQ.map_of_surjective_of_ker_le he.toCorner_surjective hker,
    fun Q' hQ' ↦ ?_⟩
  have := Ideal.comap_isMaximal_of_surjective _ he.toCorner_surjective (K := Q')
  rw [← Ideal.map_comap_of_surjective _ he.toCorner_surjective Q', h _ this ?_]
  have h1 : algebraMap R he.Corner e = 1 := Subtype.ext he.eq
  simpa [h1] using Q'.one_notMem

/-- Base change along an `R`-algebra map `ψ : R' →ₐ[R] R` gives `R' ⊗[R] A →ₐ[R] A`; an ideal `I`
of `R' ⊗[R] A` whose preimage in `R'` contains the kernel of `ψ` is the preimage under this map of
its own preimage in `A`. -/
theorem Algebra.TensorProduct.comap_lift_comap_includeRight {R R' A : Type*} [CommRing R]
    [CommRing R'] [CommRing A] [Algebra R R'] [Algebra R A] (ψ : R' →ₐ[R] R)
    {I : Ideal (R' ⊗[R] A)} (hI : RingHom.ker ψ ≤ I.under R') :
    (I.comap includeRight).comap (lift ((Algebra.ofId R A).comp ψ) (.id R A) fun _ _ ↦ .all _ _) =
      I := by
  have : (Ideal.Quotient.mkₐ R I).comp
      (includeRight.comp (lift ((Algebra.ofId R A).comp ψ) (.id R A) fun _ _ ↦ .all _ _)) =
        Ideal.Quotient.mkₐ R I := by
    ext r
    · simpa [Ideal.Quotient.eq, sub_tmul] using hI (x := algebraMap R R' (ψ r) - r) (by simp)
    · simp
  ext x
  simpa [Ideal.Quotient.eq_zero_iff_mem] using congr($this x = 0)

theorem Algebra.TensorProduct.under_comap_lift {R A B C : Type*} [CommSemiring R]
    [CommSemiring A] [CommSemiring B] [CommSemiring C] [Algebra R A] [Algebra R B] [Algebra R C]
    (f : A →ₐ[R] C) (g : B →ₐ[R] C) (hfg : ∀ x y, Commute (f x) (g y)) (M : Ideal C) :
    (M.comap (lift f g hfg)).under A = M.comap f := by
  ext
  simp [Ideal.under]

/-- A prime `P` of an étale algebra over a Henselian local ring `R` that lies over the maximal
ideal with trivial residue field extension comes from an `R`-algebra map to `R`. -/
theorem HenselianLocalRing.exists_algHom_comap_maximalIdeal_eq {R' : Type*} [CommRing R']
    [Algebra R R'] [Algebra.Etale R R'] (P : Ideal R') [P.IsPrime] [P.LiesOver 𝓂[R]]
    (hP : Function.Bijective (Ideal.ResidueField.mapₐ 𝓂[R] P (Algebra.ofId _ _) (P.over_def _))) :
    ∃ ψ : R' →ₐ[R] R, 𝓂[R].comap ψ = P := by
  let φ : 𝓀[R] ≃ₐ[R] P.ResidueField := (AlgEquiv.ofBijective
    (IsScalarTower.toAlgHom R (R ⧸ 𝓂[R]) 𝓂[R].ResidueField)
    (Ideal.bijective_algebraMap_quotient_residueField _)).trans (.ofBijective _ hP)
  obtain ⟨ψ, hψ⟩ := exists_lift_of_to_ResidueField
    (φ.symm.toAlgHom.comp (IsScalarTower.toAlgHom R R' _))
  refine ⟨ψ, ?_⟩
  rw [← P.ker_algebraMap_residueField,
    ← RingHom.ker_comp_of_injective _ (f := (φ.symm : _ →+* 𝓀[R])) φ.symm.injective,
    ← IsLocalRing.ker_residue, ← Ideal.comap_coe, RingHom.comap_ker]
  exact congr(RingHom.ker ($hψ.symm : R' →+* 𝓀[R]))

attribute [local instance] Localization.AtPrime.algebraOfLiesOver in
set_option backward.isDefEq.respectTransparency false in
/-- A finite algebra `A` over a Henselian local ring is a finite product of local rings: the
corners of `A` at some complete family of orthogonal idempotents are local, and `A` is their
product by `CompleteOrthogonalIdempotents.ringEquivOfComm` (Stacks project, tag 04GH). -/
lemma HenselianLocalRing.exists_completeOrthogonalIdempotents_forall_isLocalRing
    {R A : Type*} [CommRing R]
    [HenselianLocalRing R] [CommRing A] [Algebra R A] [Module.Finite R A] :
    ∃ (n : ℕ) (e : Fin n → A) (he : CompleteOrthogonalIdempotents e),
      ∀ i, IsLocalRing (he.idem i).Corner := by
  obtain ⟨R', _, _, _, P, _, _, n, e, he, P', _, _, hP, hP', H⟩ :=
    Algebra.exists_etale_completeOrthogonalIdempotents_forall_liesOver_eq (R := R) (S := A) 𝓂[R]
  obtain ⟨ψ, rfl⟩ := exists_algHom_comap_maximalIdeal_eq P hP
  let ψ' : R' ⊗[R] A →ₐ[R] A :=
    Algebra.TensorProduct.lift ((Algebra.ofId _ _).comp ψ) (.id R A) fun _ _ ↦ .all _ _
  have hψ' (M : Ideal A) [M.IsMaximal] : (M.comap ψ').LiesOver (𝓂[R].comap ψ) := ⟨by
    rw [Algebra.TensorProduct.under_comap_lift,
      ← eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := R) M)]
    rfl⟩
  have h₁ : ψ' (e (.last n)) = 0 := ((he.idem _).map ψ').eq_zero_of_mem_jacobson <| by
    rw [Ring.jacobson_eq_sInf_isMaximal]
    exact Ideal.mem_sInf.mpr fun M (_ : M.IsMaximal) ↦ (H _ inferInstance (hψ' M)).1
  refine ⟨n, _, (he.map ψ'.toRingHom).comp_castSucc_of_last_eq_zero h₁, fun i ↦ ?_⟩
  have hQ := Algebra.TensorProduct.comap_lift_comap_includeRight ψ (I := P' i)
    ((Ideal.comap_mono bot_le).trans ((P' i).over_def (𝓂[R].comap ψ)).le)
  refine ((he.idem _).map ψ').isLocalRing_corner
    (Q := (P' i).comap Algebra.TensorProduct.includeRight) (fun h ↦ hP' i (hQ.le h))
    fun M _ hM ↦ ?_
  rw [← (H _ inferInstance (hψ' M)).2 i hM, Ideal.comap_comapₐ,
    Algebra.TensorProduct.lift_comp_includeRight', Ideal.comap_idₐ]

lemma Module.finrank_pos_of_free {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] [Nontrivial M] : 0 < Module.finrank R M := by
  nontriviality R
  simpa [Module.finrank_eq_card_chooseBasisIndex] using Fintype.card_pos

lemma IsIdempotentElem.ker_toCorner_le_of_notMem {S : Type*} [CommRing S] {e : S}
    (he : IsIdempotentElem e) {P : Ideal S} [P.IsPrime] (heP : e ∉ P) :
    RingHom.ker (algebraMap S he.Corner) ≤ P := by
  rw [he.ker_toCorner, Ideal.span_singleton_le_iff_mem]
  exact (‹P.IsPrime›.mem_or_mem (by simp [mul_sub, he.eq])).resolve_left heP

lemma IsLocalRing.isUnit_of_surjective_of_ker_le {S T : Type*} [CommRing S] [CommRing T]
    [IsLocalRing T] {f : S →+* T} (hf : Function.Surjective f) {P : Ideal S} [P.IsMaximal]
    (hP : RingHom.ker f ≤ P) {s : S} (hs : s ∉ P) : IsUnit (f s) := by
  have := Ideal.IsMaximal.map_of_surjective_of_ker_le hf hP
  rwa [← notMem_maximalIdeal, ← eq_maximalIdeal this, ← Ideal.mem_comap,
    Ideal.comap_map_of_surjective' _ hf, sup_eq_left.mpr hP]

lemma Polynomial.aeval_one_tmul {R K B : Type*} [CommSemiring R]
    [CommSemiring K] [Algebra R K] [Semiring B] [Algebra R B] (x : B) (p : R[X]) :
    aeval (1 ⊗ₜ[R] x : K ⊗[R] B) p = 1 ⊗ₜ aeval x p :=
  aeval_algHom_apply Algebra.TensorProduct.includeRight x p

lemma Polynomial.eq_algebraMap_of_aeval_eq_zero_of_isUnit {k T : Type*} [CommRing k] [Ring T]
    [Algebra k T] {f g : k[X]} {a : k} (hfg : f = (X - C a) * g) {r : T} (hf : aeval r f = 0)
    (hg : IsUnit (aeval r g)) : r = algebraMap k T a := by
  simpa [hfg, sub_eq_zero, hg.mul_left_eq_zero] using hf

attribute [local instance] RingHom.ker_isPrime in
theorem HenselianLocalRing.of_finite_aux
    {A : Type*} [CommRing A] [IsLocalRing A]
    (f : A[X]) (a₀ : A) (ha₀ : eval a₀ f ∈ 𝓂[A])
    (ha₀' : IsUnit (eval a₀ (derivative f))) (e : AdjoinRoot f)
    (he : IsIdempotentElem e) [IsLocalRing he.Corner]
    (ha₀'' : AdjoinRoot.liftAlgHom _ (Algebra.ofId _ 𝓀[A]) (algebraMap _ _ a₀)
      (by simpa using ha₀) e ≠ 0) :
    1 ⊗ₜ[A] (algebraMap (AdjoinRoot f) he.Corner) (AdjoinRoot.root f) = residue A a₀ ⊗ₜ[A] 1 := by
  let φ : AdjoinRoot f →ₐ[A] 𝓀[A] := AdjoinRoot.liftAlgHom _ (Algebra.ofId _ _)
    (algebraMap _ _ a₀) (by simpa using ha₀)
  have hφ : Function.Surjective φ := residue_surjective.forall.mpr fun x ↦ ⟨.of f x, by simp [φ]⟩
  have := RingHom.ker_isMaximal_of_surjective _ hφ
  obtain ⟨g, hg⟩ : X - C (residue A a₀) ∣ f.map (residue A) := by
    simpa [dvd_iff_isRoot, eval_map] using ha₀
  obtain ⟨g, rfl⟩ := Polynomial.map_surjective _ residue_surjective g
  have hga₀ : residue A (eval a₀ g) ≠ 0 := by
    rw [← residue_ne_zero_iff_isUnit, ← eval_map_apply, ← derivative_map, hg] at ha₀'
    simpa [derivative_mul] using ha₀'
  rw [← ResidueField.algebraMap_eq] at hg
  refine Polynomial.eq_algebraMap_of_aeval_eq_zero_of_isUnit (T := 𝓀[A] ⊗[A] he.Corner) hg ?_ ?_
  all_goals rw [aeval_map_algebraMap, Polynomial.aeval_one_tmul, aeval_algebraMap_apply,
    AdjoinRoot.aeval_eq]
  · simp
  · exact (IsLocalRing.isUnit_of_surjective_of_ker_le he.toCorner_surjective
      (he.ker_toCorner_le_of_notMem (P := RingHom.ker φ) ha₀'')
      (by simpa [φ] using hga₀)).map Algebra.TensorProduct.includeRight

/-- The corner `he.Corner` is a direct summand of `S`, so it is projective when `S` is. -/
theorem IsIdempotentElem.projective_corner {A S : Type*} [CommSemiring A] [CommSemiring S]
    [Algebra A S] [Module.Projective A S] {e : S} (he : IsIdempotentElem e) :
    Module.Projective A he.Corner :=
  .of_split ⟨⟨Subtype.val, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ (IsScalarTower.toAlgHom A S _).toLinearMap
    (LinearMap.ext fun a ↦ Subtype.ext ((Subsemigroup.mem_corner_iff he).mp a.prop).2)

theorem Algebra.TensorProduct.surjective_algebraMap_of_adjoin_eq_top {A K S : Type*}
    [CommSemiring A] [CommSemiring K] [Semiring S] [Algebra A K] [Algebra A S] {t : Set S}
    (ht : adjoin A t = ⊤) (h : ∀ x ∈ t, (1 : K) ⊗ₜ[A] x ∈ Set.range (algebraMap K (K ⊗[A] S))) :
    Function.Surjective (algebraMap K (K ⊗[A] S)) := by
  rw [surjective_algebraMap_iff, ← adjoin_one_tmul_image_eq_top t ht, eq_bot_iff, adjoin_le_iff]
  exact Set.image_subset_iff.mpr h

/-- A nonzero finite free `A`-algebra `S` is `A` itself as soon as `K ⊗[A] S` is `K` itself: its
rank is that of `K ⊗[A] S` over `K`, which is at most one. -/
theorem Algebra.bijective_algebraMap_of_surjective_tensorProduct {A K S : Type*}
    [CommRing A] [CommRing K] [Nontrivial K] [Ring S] [Nontrivial S] [Algebra A K] [Algebra A S]
    [Module.Free A S] [Module.Finite A S] (h : Function.Surjective (algebraMap K (K ⊗[A] S))) :
    Function.Bijective (algebraMap A S) := by
  have := (algebraMap A K).domain_nontrivial
  refine finrank_eq_one_iff_bijective_algebraMap.mp (le_antisymm ?_ Module.finrank_pos_of_free)
  rw [← Module.finrank_baseChange (R := K), finrank_le_one_iff]
  exact ⟨1, h.forall.mpr fun x ↦ ⟨x, by simp [Algebra.smul_def]⟩⟩

/-- Let `S` be a nonzero finite flat algebra over a local ring `A` and a quotient of
`AdjoinRoot f`, such that the root of `f` becomes `a₀` in `ResidueField A ⊗[A] S`. Then `f` has
a root in `A` lifting `a₀`. -/
theorem IsLocalRing.exists_isRoot_sub_mem_maximalIdeal_of_surjective {A S : Type*} [CommRing A]
    [IsLocalRing A] [CommRing S] [Nontrivial S] [Algebra A S] [Module.Flat A S] [Module.Finite A S]
    {f : A[X]} {φ : AdjoinRoot f →ₐ[A] S} (hφ : Function.Surjective φ) {a₀ : A}
    (h : (1 : 𝓀[A]) ⊗ₜ[A] φ (AdjoinRoot.root f) = residue A a₀ ⊗ₜ 1) :
    ∃ a, f.IsRoot a ∧ a - a₀ ∈ 𝓂[A] := by
  have : Module.Free A S := Module.free_of_flat_of_isLocalRing
  have H : Function.Surjective (algebraMap 𝓀[A] (𝓀[A] ⊗[A] S)) :=
    Algebra.TensorProduct.surjective_algebraMap_of_adjoin_eq_top (t := {φ (AdjoinRoot.root f)})
      (by rwa [← Set.image_singleton, Algebra.adjoin_image, AdjoinRoot.adjoinRoot_eq_top,
        Algebra.map_top, AlgHom.range_eq_top]) (by simp [h])
  have hb := Algebra.bijective_algebraMap_of_surjective_tensorProduct H
  obtain ⟨a, ha⟩ := hb.2 (φ (AdjoinRoot.root f))
  refine ⟨a, hb.1 ?_, ?_⟩
  · simp [← coe_aeval_eq_eval, ← aeval_algebraMap_apply, ha, aeval_algHom_apply]
  · rw [← residue_eq_zero_iff, map_sub, sub_eq_zero]
    apply (algebraMap 𝓀[A] (𝓀[A] ⊗[A] S)).injective
    simpa [ha, ← ResidueField.algebraMap_eq, Algebra.TensorProduct.tmul_one_eq_one_tmul] using h

/-- A finite local algebra over a Henselian local ring is Henselian (Stacks project, tag 04GH). -/
lemma HenselianLocalRing.of_finite
    {R A : Type*} [CommRing R] [HenselianLocalRing R] [CommRing A] [Algebra R A]
    [Module.Finite R A] [IsLocalRing A] : HenselianLocalRing A := by
  refine ⟨fun f hf a₀ ha₀ ha₀' ↦ ?_⟩
  have := hf.finite_adjoinRoot
  have := hf.free_adjoinRoot
  have : Module.Finite R (AdjoinRoot f) := .trans A _
  obtain ⟨n, e, he, h⟩ := exists_completeOrthogonalIdempotents_forall_isLocalRing
    (R := R) (A := AdjoinRoot f)
  let φ : AdjoinRoot f →ₐ[A] 𝓀[A] := AdjoinRoot.liftAlgHom _ (Algebra.ofId _ _)
    (algebraMap _ _ a₀) (by simpa using ha₀)
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := .univ)
    (f := fun i ↦ φ (e i)) (by simp [← map_sum, he.complete])
  have : Module.Finite A (he.idem i).Corner := .of_surjective
    (IsScalarTower.toAlgHom _ (AdjoinRoot f) _).toLinearMap (he.idem i).toCorner_surjective
  have := (he.idem i).projective_corner (A := A)
  exact IsLocalRing.exists_isRoot_sub_mem_maximalIdeal_of_surjective
    (φ := IsScalarTower.toAlgHom _ _ _) (he.idem i).toCorner_surjective
    (of_finite_aux f a₀ ha₀ ha₀' _ (he.idem i) hi)

instance {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [IsLocalRing R]
    [Algebra.IsIntegral R S] [Nontrivial S] : IsLocalHom (algebraMap R S) := by
  have : (algebraMap R S).kerLift.IsIntegral :=
    .tower_top (Ideal.Quotient.mk _) _
      (by have := algebraMap_isIntegral_iff.mpr ‹Algebra.IsIntegral R S›; exact this)
  have := this.isLocalHom (algebraMap R S).kerLift_injective
  have : Nontrivial (R ⧸ RingHom.ker (algebraMap R S)) :=
    Ideal.Quotient.nontrivial_iff.mpr (RingHom.ker_ne_top _)
  have : IsLocalHom (Ideal.Quotient.mk (RingHom.ker (algebraMap R S))) :=
    .of_surjective _ Ideal.Quotient.mk_surjective
  exact RingHom.isLocalHom_comp (algebraMap R S).kerLift (Ideal.Quotient.mk _)

lemma HenselianLocalRing.exist_residueFieldMap_eq_of_etale {A B : Type*}
    [CommRing A] [IsLocalRing A] [Algebra R A]
      [IsLocalHom (algebraMap R A)] [Algebra.Etale R A]
    [CommRing B] [IsLocalRing B] [Algebra R B] [Module.Finite R B]
    (f : 𝓀[A] →ₐ[𝓀[R]] 𝓀[B]) :
    ∃ (g : A →ₐ[R] B) (_ : IsLocalHom g.toRingHom), ResidueField.map g.toRingHom = f.toRingHom := by
  have : HenselianLocalRing B := .of_finite (R := R)
  let f' : B ⊗[R] A →ₐ[B] 𝓀[B] :=
    Algebra.TensorProduct.lift (Algebra.ofId _ _)
      ((f.restrictScalars R).comp <| IsScalarTower.toAlgHom _ _ _) fun _ _ ↦ .all _ _
  obtain ⟨g, hg⟩ := exists_lift_of_to_ResidueField f'
  let g' := (g.restrictScalars R).comp Algebra.TensorProduct.includeRight
  have H (x : _) : residue B (g' x) = f (residue _ x) := by
    trans f' (1 ⊗ₜ x)
    · exact congr($hg (1 ⊗ₜ x)).symm
    · simp [f']
  have : IsLocalHom g'.toRingHom := by
    refine ⟨fun x hx ↦ ?_⟩
    rw [← residue_ne_zero_iff_isUnit] at hx
    simpa [H, f'] using hx
  refine ⟨g', this, ?_⟩
  ext x
  obtain ⟨x, rfl⟩ := residue_surjective x
  simp [ResidueField.map_residue, H]

lemma IsLocalRing.eq_of_eval_derivative_notMem
    (p : R[X]) (a b : R) (ha : p.eval a = 0) (hb : p.eval b = 0) (hab : a - b ∈ 𝓂[R])
    (ha' : p.derivative.eval a ∉ 𝓂[R]) : a = b := by
  obtain ⟨c, hc⟩ : ∃ c, c * (b - a) * (b - a) + eval a (derivative p) * (b - a) = 0 := by
    have : (taylor a p).eval (b - a) = 0 := by
      rw [taylor_eval]; simp [hb]
    rw [eval_eq_sum_range' (n := (taylor (b - a) p).natDegree + 2),
      Finset.sum_range_succ',  Finset.sum_range_succ'] at this
    · simp only [natDegree_taylor, pow_add, pow_one, ← mul_assoc, ← Finset.sum_mul, zero_add,
        taylor_coeff_one, taylor_coeff_zero, ha, pow_zero, mul_one, add_zero] at this
      exact ⟨_, this⟩
    · simp
  have hc' : IsUnit (c * (b - a) + eval a (derivative p)) := by
    rwa [← @not_not (IsUnit _), ← mem_nonunits_iff, ← mem_maximalIdeal,
      Ideal.add_mem_iff_right]
    exact Ideal.mul_mem_left _ _ (sub_mem_comm_iff.mpr hab)
  rwa [← add_mul, hc'.mul_right_eq_zero, sub_eq_zero, eq_comm] at hc

lemma HenselianLocalRing.eq_of_toAlgHom_residueField_comp_eq_of_isStandardEtale
    {A : Type*} [CommRing A] [Algebra R A] [Algebra.IsStandardEtale R A] (f₁ f₂ : A →ₐ[R] R)
    (H : (IsScalarTower.toAlgHom _ _ (ResidueField R)).comp f₁ =
      (IsScalarTower.toAlgHom _ _ _).comp f₂) : f₁ = f₂ := by
  obtain ⟨𝓟⟩ := Algebra.IsStandardEtale.nonempty_standardEtalePresentation (R := R) (S := A)
  apply 𝓟.hom_ext
  apply IsLocalRing.eq_of_eval_derivative_notMem 𝓟.f
  · rw [← coe_aeval_eq_eval, aeval_algHom_apply, 𝓟.hasMap.1, map_zero]
  · rw [← coe_aeval_eq_eval, aeval_algHom_apply, 𝓟.hasMap.1, map_zero]
  · rw [← residue_eq_zero_iff, map_sub, sub_eq_zero]
    exact congr($H _)
  · rw [← coe_aeval_eq_eval, aeval_algHom_apply]
    simpa using 𝓟.hasMap.isUnit_derivative_f.map f₁

lemma HenselianLocalRing.eq_of_toAlgHom_residueField_comp_eq
    {A : Type*} [CommRing A] [Algebra R A] [Algebra.Etale R A] (f₁ f₂ : A →ₐ[R] R)
    (H : (IsScalarTower.toAlgHom _ _ (ResidueField R)).comp f₁ =
      (IsScalarTower.toAlgHom _ _ _).comp f₂) : f₁ = f₂ := by
  let P := RingHom.ker ((IsScalarTower.toAlgHom R R 𝓀[R]).comp f₁).toRingHom
  have : P.IsPrime := RingHom.ker_isPrime _
  obtain ⟨r, hrP, _⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := R) P
  have hf₁ : IsUnit (f₁ r) := by
    rw [← residue_ne_zero_iff_isUnit]
    exact hrP
  have hf₂ : IsUnit (f₂ r) := by
    rw [← residue_ne_zero_iff_isUnit]
    refine congr($H r).symm.trans_ne hrP
  have : IsLocalization.liftAlgHom (S := Localization.Away r) (f := f₁) (M := .powers r)
        (by simp [Submonoid.mem_powers_iff, hf₁.pow _]) =
      IsLocalization.liftAlgHom (f := f₂) (M := .powers r)
        (by simp [Submonoid.mem_powers_iff, hf₂.pow _]) := by
    apply eq_of_toAlgHom_residueField_comp_eq_of_isStandardEtale
    apply IsLocalization.algHom_ext (.powers r)
    ext x
    simpa [Algebra.algHom] using congr($H x)
  ext x
  simpa using congr($this (algebraMap _ _ x))

lemma HenselianLocalRing.eq_of_residueFieldMap_eq {A B : Type*}
    [CommRing A] [IsLocalRing A] [Algebra R A]
    [Algebra.Etale R A]
    [CommRing B] [IsLocalRing B] [Algebra R B] [Module.Finite R B]
    (f₁ f₂ : A →ₐ[R] B) [IsLocalHom f₁.toRingHom] [IsLocalHom f₂.toRingHom]
    (H : ResidueField.map f₁.toRingHom = ResidueField.map f₂.toRingHom) : f₁ = f₂ := by
  have : HenselianLocalRing B := .of_finite (R := R)
  have := eq_of_toAlgHom_residueField_comp_eq (R := B) (A := B ⊗[R] A)
    (Algebra.TensorProduct.lift (Algebra.ofId _ _) f₁ fun _ _ ↦ .all _ _)
    (Algebra.TensorProduct.lift (Algebra.ofId _ _) f₂ fun _ _ ↦ .all _ _)
    (by ext a; simpa using congr($H (algebraMap _ _ a)))
  ext x
  simpa using congr($this (1 ⊗ₜ x))

lemma HenselianLocalRing.exist_algEquiv_residueFieldMap_eq_of_etale
    {R A B : Type*} [CommRing R] [HenselianLocalRing R]
    [CommRing A] [IsLocalRing A] [Algebra R A]
    [Module.Finite R A] [Algebra.Etale R A]
    [CommRing B] [IsLocalRing B] [Algebra R B] [Module.Finite R B] [Algebra.Etale R B]
    (f : 𝓀[A] ≃ₐ[𝓀[R]] 𝓀[B]) :
    ∃ (g : A ≃ₐ[R] B) (_ : IsLocalHom g.toRingHom), ResidueField.map g.toRingHom = f.toRingHom := by
  obtain ⟨φ, hφ, hφ'⟩ := exist_residueFieldMap_eq_of_etale f.toAlgHom
  obtain ⟨ψ, hψ, hψ'⟩ := exist_residueFieldMap_eq_of_etale f.symm.toAlgHom
  have : φ.comp ψ = .id _ _ := by
    have : IsLocalHom (AlgHom.id R B).toRingHom := by dsimp; infer_instance
    have : IsLocalHom (φ.comp ψ).toRingHom := by
      dsimp [AlgHom.comp_toRingHom] at hφ hψ ⊢; exact RingHom.isLocalHom_comp _ _
    apply eq_of_residueFieldMap_eq
    dsimp [AlgHom.comp_toRingHom] at hφ hψ ⊢ hφ' hψ'
    simp only [ResidueField.map_comp, ResidueField.map_id, *]
    ext; simp
  have : ψ.comp φ = .id _ _ := by
    have : IsLocalHom (AlgHom.id R A).toRingHom := by dsimp; infer_instance
    have : IsLocalHom (ψ.comp φ).toRingHom := by
      dsimp [AlgHom.comp_toRingHom] at hφ hψ ⊢; exact RingHom.isLocalHom_comp _ _
    apply eq_of_residueFieldMap_eq
    dsimp [AlgHom.comp_toRingHom] at hφ hψ ⊢ hφ' hψ'
    simp only [ResidueField.map_comp, ResidueField.map_id, *]
    ext; simp
  exact ⟨.ofAlgHom φ ψ ‹_› ‹_›, _, hφ'⟩

end

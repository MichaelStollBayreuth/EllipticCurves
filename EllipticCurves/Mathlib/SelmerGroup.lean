/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

public import EllipticCurves.Mathlib.Basic
public import EllipticCurves.Mathlib.SIntegers
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.RingTheory.DedekindDomain.SelmerGroup

import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.NumberTheory.NumberField.ClassNumber

/-!
# Finiteness of Selmer groups

Let `R` be a Dedekind domain with fraction field `K`, let `S` be a set of primes of `R` and let
`n` be a positive integer. `Mathlib.RingTheory.DedekindDomain.SelmerGroup` defines the Selmer
group `K(S,n) ≤ Kˣ/(Kˣ)ⁿ` as the classes whose `v`-adic valuation is divisible by `n` for all
`v ∉ S`, and records as a `TODO` both the maps in the fundamental exact sequence and the
finiteness of `K(S,n)`. This file supplies them. The proof of the Weak Mordell-Weil theorem
(`EllipticCurves.WeakMordellWeil`, Step 7) needs the finiteness for each field factor of the
étale algebra `K[X]/(f)` of the cubic `f`.

## The hypotheses

The finiteness of `K(S,n)` is *not* automatic for a general Dedekind domain: it fails already for
`R = K` a field with `Kˣ` not `n`-divisible-of-finite-index. The fundamental exact sequence
```
1 → 𝒪_S(K)ˣ / (𝒪_S(K)ˣ)ⁿ → K(S,n) → Cl_S(R)[n] → 1
```
shows that the two things one needs are

* the `S`-unit group `Set.unit S K` is finitely generated, and
* the `S`-class group `Cl_S(R)` is finite.

Each of these follows from the corresponding statement for `S = ∅` together with `S` being finite:
`Cl_S(R)` is by construction a quotient of `Cl(R)`, and `𝒪_S(K)ˣ` is an extension of a subgroup
of the free abelian group `ℤ^S` by `Rˣ`. So the weakest reasonable hypotheses, and the ones used
below, are

* `[Finite (ClassGroup R)]`,
* `[IsMulFG Rˣ]`,
* `S.Finite`, and
* `[NeZero n]`.

For `R` the ring of integers of a number field, the first is the class number theorem
(`Fintype (ClassGroup (𝓞 K))`) and the second is Dirichlet's unit theorem
(`IsMulFG (𝓞 K)ˣ`), both in Mathlib; see the section `NumberField` at the end. Nothing here
needs `R` to be of *arithmetic* type beyond these two properties, and in particular the results
apply verbatim to the ring of integers of a function field.

Note that `[NeZero n]` cannot be dropped: `K(S,0) = Kˣ`.

## Implementation

The `S`-class group is realized as `ClassGroup (S.integer K)`, the class group of the ring
`𝒪_S = Set.integer S K` of `S`-integers, which `EllipticCurves.Mathlib.SIntegers` shows to be a
Dedekind domain with fraction field `K`, height one spectrum `{v | v ∉ S}` (valuation-compatibly)
and finite class group whenever `Cl(R)` is finite. Via this dictionary the Selmer condition on a
class `u(Kˣ)ⁿ ∈ K(S,n)` says exactly that the principal fractional ideal `(u)` of `𝒪_S` has all its
valuations divisible by `n` (`IsDedekindDomain.mem_selmerGroup_iff_unitsNDivisible`), so the
`n`-th-root class map of `EllipticCurves.Mathlib.FractionalIdeal` (`FractionalIdeal.nthRootClass`,
built from the isomorphism of the group of fractional ideals with the free abelian group on the
primes) descends to the right-hand map `toSClassGroup : K(S,n) →* Cl(𝒪_S)` of the fundamental exact
sequence.

Note that `IsDedekindDomain.toSClassGroup` is *not* surjective onto `Cl(𝒪_S)` in general: its image
is the `n`-torsion subgroup (`IsDedekindDomain.range_toSClassGroup`), as the sequence above says.

## Main definitions

* `IsDedekindDomain.sUnitValuation`: the tuple of `v`-adic valuations of an `S`-unit,
  for `v ∈ S`.
* `IsDedekindDomain.sUnitToSelmer` and `IsDedekindDomain.sUnitModPowToSelmer`: the left-hand map
  of the fundamental exact sequence.
* `IsDedekindDomain.toSClassGroup`: the right-hand map of the fundamental exact sequence.

## Main statements

* `IsDedekindDomain.isMulFG_sUnit`: finite generation of the `S`-unit group, and
  `IsDedekindDomain.finrank_sUnit`: its rank is `rank Rˣ + |S|` when moreover the class group of `R`
  is finite.
* `IsDedekindDomain.ker_toSClassGroup`: exactness of the fundamental sequence in the middle.
* `IsDedekindDomain.range_toSClassGroup`: exactness on the right; the image is the `n`-torsion
  of the class group.
* `IsDedekindDomain.finite_selmerGroup`: **the main result**, `K(S,n)` is finite.
* `IsDedekindDomain.selmerGroup.fromUnitLift_surjective`: over a discrete valuation ring `B`
  with fraction field `L`, every class in the Selmer group `L(∅,n)` comes from a unit of `B`.
-/

@[expose] public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum FractionalIdeal

open scoped nonZeroDivisors

/-!
### Finite generation: subgroups of commutative groups, extensions
-/

/-- A subgroup of a finitely generated commutative additive group is finitely generated, since `ℤ`
is a Noetherian ring. -/
-- See note [lower instance priority]
instance (priority := 100) AddCommGroup.isAddFG_addSubgroup {G : Type*} [AddCommGroup G]
    [IsAddFG G] (H : AddSubgroup G) : IsAddFG H :=
  H.toIntSubmodule_toAddSubgroup ▸
    (Submodule.fg_iff_addSubgroup_fg _).mp (IsNoetherian.noetherian H.toIntSubmodule)

/-- A subgroup of a finitely generated commutative group is finitely generated, since `ℤ` is a
Noetherian ring. -/
@[to_additive existing]
-- See note [lower instance priority]
instance (priority := 100) CommGroup.isMulFG_subgroup {G : Type*} [CommGroup G] [IsMulFG G]
    (H : Subgroup G) : IsMulFG H :=
  (Subgroup.fg_iff_add_fg H).mpr inferInstance

section Extension

variable {G : Type*} [Group G]

open Subgroup in
/-- If `G' → G → G'' → 1` is exact and `G'` and `G''` are finitely generated, then so is `G`.
Of the exactness at `G`, only `g.ker ≤ f.range` is needed. -/
@[to_additive /-- If `G' → G → G'' → 0` is exact and `G'` and `G''` are finitely generated, then
so is `G`. Of the exactness at `G`, only `g.ker ≤ f.range` is needed. -/]
theorem IsMulFG.of_ker_le_range {G' G'' : Type*} [Group G'] [Group G''] (f : G' →* G)
    (g : G →* G'') (hfg : g.ker ≤ f.range) (hg : Function.Surjective g)
    [IsMulFG G'] [IsMulFG G''] : IsMulFG G := by
  obtain ⟨t, ht⟩ := Group.exists_of_isMulFG G''
  have : Codisjoint (closure (Function.surjInv hg '' t)) f.range := by
    refine .mono_right hfg (map_eq_range_iff.mp ?_)
    simp [MonoidHom.map_closure, Set.image_image, Function.surjInv_eq hg, ht,
      MonoidHom.range_eq_top.mpr hg]
  exact isMulFG_top_iff.mp (this.eq_top ▸ inferInstance)

@[to_additive]
theorem IsMulFG.of_subgroup_quotient (H : Subgroup G) [H.Normal] [IsMulFG H] [IsMulFG (G ⧸ H)] :
    IsMulFG G :=
  .of_ker_le_range H.subtype (QuotientGroup.mk' H) (by simp) (QuotientGroup.mk'_surjective H)

end Extension

/-- If `K` is a finite subgroup not contained in `H`, then `H ⊓ K` is at most half of `K`. -/
theorem Subgroup.two_mul_card_inf_le_card_of_not_le {G : Type*} [Group G] {H K : Subgroup G}
    [Finite K] (h : ¬ K ≤ H) : 2 * Nat.card (H ⊓ K : Subgroup G) ≤ Nat.card K := by
  rw [← H.relIndex_mul_card K]
  gcongr
  exact (H.subgroupOf K).one_lt_index_of_ne_top (mt Subgroup.subgroupOf_eq_top.mp h)

/-- If a finite subgroup `X` contains an element on which `φ` does not vanish, then
`X ∩ ker φ` is at most half of `X`. -/
theorem Subgroup.two_mul_card_inf_ker_le {G H : Type*} [Group G] [Group H] {X : Subgroup G}
    [Finite X] (φ : G →* H) {x : G} (hx : x ∈ X) (hφx : φ x ≠ 1) :
    2 * Nat.card (X ⊓ φ.ker : Subgroup G) ≤ Nat.card X :=
  inf_comm X φ.ker ▸ Subgroup.two_mul_card_inf_le_card_of_not_le fun hle ↦ hφx (hle hx)

lemma AddMonoidHom.ker_nsmulAddMonoidHom {G : Type*} [AddCommGroup G] [HasUniqueDiv G] {n : ℕ}
    (hn : n ≠ 0) : (nsmulAddMonoidHom (α := G) n).ker = ⊥ :=
  AddMonoidHom.ker_eq_bot _ fun _ _ hab ↦
    nsmul_right_injective hn (by simpa only [nsmulAddMonoidHom_apply] using hab)

/-- On a commutative ring, the range of multiplication by `n` as an additive map is the
ideal generated by `n`. -/
lemma AddMonoidHom.range_nsmulAddMonoidHom (R : Type*) [CommRing R] (n : ℕ) :
    (nsmulAddMonoidHom (α := R) n).range = (Ideal.span {(n : R)}).toAddSubgroup := by
  ext x
  simp only [AddMonoidHom.mem_range, nsmulAddMonoidHom_apply, Submodule.mem_toAddSubgroup,
    Ideal.mem_span_singleton']
  constructor <;> exact fun ⟨c, hc⟩ ↦ ⟨c, by rw [← hc, nsmul_eq_mul, mul_comm]⟩

open AddSubgroup in
/-- The second isomorphism theorem applied to `ker(n • ·)` and `U`:
`(U : ker(n • ·) ⊔ U) · #U[n] = #G[n]` (a step of
`AddSubgroup.index_range_nsmul_mul_card_ker`). -/
private lemma relIndex_sup_ker_mul_card_ker {G : Type*} [AddCommGroup G]
    (U : AddSubgroup G) (n : ℕ) :
    U.relIndex ((nsmulAddMonoidHom (α := G) n).ker ⊔ U) *
        Nat.card (nsmulAddMonoidHom (α := U) n).ker =
      Nat.card (nsmulAddMonoidHom (α := G) n).ker := by
  set φG := nsmulAddMonoidHom (α := G) n
  set φU := nsmulAddMonoidHom (α := U) n
  have h2 : Nat.card (φG.ker ⧸ U.addSubgroupOf φG.ker) = U.relIndex (φG.ker ⊔ U) :=
    Nat.card_congr (QuotientAddGroup.quotientInfEquivSumNormalQuotient φG.ker U).toEquiv
  have h3 : Nat.card (U.addSubgroupOf φG.ker) = Nat.card φU.ker :=
    Nat.card_congr
      ⟨fun x ↦ ⟨⟨(x : G), x.prop⟩, Subtype.ext (x : φG.ker).prop⟩,
        fun y ↦ ⟨⟨(y : U), congr(Subtype.val $(y.prop))⟩, (y : U).prop⟩,
        fun x ↦ rfl, fun y ↦ rfl⟩
  rw [← h2, ← h3]
  exact (card_eq_card_quotient_mul_card_addSubgroup _).symm

open AddSubgroup in
/-- For a subgroup `U` of finite index in an abelian group `G` and any `n`,
`#(G/nG) · #U[n] = #G[n] · #(U/nU)`: the quantity `#(G/nG) / #G[n]` is insensitive to
passing to a subgroup of finite index. -/
theorem AddSubgroup.index_range_nsmul_mul_card_ker {G : Type*} [AddCommGroup G]
    (U : AddSubgroup G) [U.FiniteIndex] (n : ℕ) :
    (nsmulAddMonoidHom (α := G) n).range.index * Nat.card (nsmulAddMonoidHom (α := U) n).ker =
      Nat.card (nsmulAddMonoidHom (α := G) n).ker *
        (nsmulAddMonoidHom (α := U) n).range.index := by
  set φG := nsmulAddMonoidHom (α := G) n
  set φU := nsmulAddMonoidHom (α := U) n
  have hUC : U ≤ φG.ker ⊔ U := le_sup_right
  have hC : (φG.ker ⊔ U).index ≠ 0 := (finiteIndex_of_le hUC).index_ne_zero
  have h := index_map (H := U) φG
  have hU : U.map φG ≤ U := map_le_iff_le_comap.2 fun _ hu ↦ U.nsmul_mem hu n
  rw [← relIndex_mul_index hU, relIndex, addSubgroupOf_map_nsmulAddMonoidHom_eq_range, sup_comm,
    ← relIndex_mul_index hUC] at h
  have hA : φG.range.index = φU.range.index * U.relIndex (φG.ker ⊔ U) :=
    mul_left_cancel₀ hC (h.symm.trans (by ring))
  rw [hA, mul_assoc, relIndex_sup_ker_mul_card_ker, mul_comm]

/-- An isomorphism of commutative groups maps the elements of order dividing `n` onto the
elements of order dividing `n`; compare `MulEquiv.map_range_powMonoidHom`. -/
@[to_additive /-- An isomorphism of additive commutative groups maps the kernel of multiplication
by `n` onto the kernel of multiplication by `n`; compare `AddEquiv.map_range_nsmulAddMonoidHom`. -/]
theorem MulEquiv.map_ker_powMonoidHom {M N : Type*} [CommGroup M] [CommGroup N] (e : M ≃* N)
    (n : ℕ) : (powMonoidHom (α := M) n).ker.map e = (powMonoidHom (α := N) n).ker := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨e.symm x, by simpa [← map_pow] using hx, e.apply_symm_apply x⟩⟩
  rintro ⟨y, hy, rfl⟩
  simpa [← map_pow] using hy

/-- The index of `n • G` is invariant under additive equivalence. -/
lemma AddEquiv.index_range_nsmulAddMonoidHom {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (e : M ≃+ N) (n : ℕ) :
    (nsmulAddMonoidHom (α := M) n).range.index = (nsmulAddMonoidHom (α := N) n).range.index := by
  simpa [AddEquiv.map_range_nsmulAddMonoidHom]
    using (AddSubgroup.index_map_equiv (nsmulAddMonoidHom (α := M) n).range e).symm

lemma nsmulAddMonoidHom_range_prod (A B : Type*) [AddCommGroup A] [AddCommGroup B] (n : ℕ) :
    (nsmulAddMonoidHom (α := A × B) n).range =
      ((nsmulAddMonoidHom (α := A) n).range).prod (nsmulAddMonoidHom (α := B) n).range := by
  ext x
  simp only [AddMonoidHom.mem_range, nsmulAddMonoidHom_apply, AddSubgroup.mem_prod]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨⟨y.1, congrArg Prod.fst hy⟩, ⟨y.2, congrArg Prod.snd hy⟩⟩,
    fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ⟨(a, b), Prod.ext ha hb⟩⟩

lemma nsmulAddMonoidHom_ker_prod (A B : Type*) [AddCommGroup A] [AddCommGroup B] (n : ℕ) :
    (nsmulAddMonoidHom (α := A × B) n).ker =
      ((nsmulAddMonoidHom (α := A) n).ker).prod (nsmulAddMonoidHom (α := B) n).ker := by
  ext x
  simp [AddMonoidHom.mem_ker, AddSubgroup.mem_prod, Prod.ext_iff]

/-- A finite module over a ring of characteristic zero has rank `0`. -/
lemma Module.rank_eq_zero_of_finite (R M : Type*) [Ring R] [CharZero R] [AddCommGroup M]
    [Module R M] [Finite M] :
    Module.rank R M = 0 :=
  rank_eq_zero_iff.mpr fun x ↦ ⟨addOrderOf x, Nat.cast_ne_zero.mpr (addOrderOf_pos x).ne',
    by rw [Nat.cast_smul_eq_nsmul]; exact addOrderOf_nsmul_eq_zero x⟩

universe v in
/-- Over a ring with the rank-nullity property, the rank of a product is the sum of the ranks.
See `rank_prod'` for free modules over a ring with the strong rank condition. -/
theorem rank_prod_of_hasRankNullity {R : Type*} {M N : Type v} [Ring R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] [HasRankNullity.{v} R] :
    Module.rank R (M × N) = Module.rank R M + Module.rank R N := by
  rw [← (LinearMap.fst R M N).rank_range_add_rank_ker, Submodule.range_fst, rank_top,
    LinearMap.ker_fst, rank_range_of_injective _ LinearMap.inr_injective]

open scoped DirectSum in
open Module in
/-- **The index of `n • G` in a finitely generated commutative group** `G` is
`n ^ rank G * #G[n]`, where `G[n]` is the `n`-torsion subgroup. This extends
`AddSubgroup.index_range_nsmul` (the free case) to arbitrary finitely generated groups. -/
theorem AddSubgroup.index_range_nsmul_of_isAddFG (G : Type*) [AddCommGroup G] [IsAddFG G]
    {n : ℕ} (hn : n ≠ 0) :
    (nsmulAddMonoidHom (α := G) n).range.index =
      n ^ finrank ℤ G * Nat.card (nsmulAddMonoidHom (α := G) n).ker := by
  obtain ⟨r, ι, _, p, hp, e, ⟨eqv⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod G
  have (i : ι) : NeZero (p i ^ e i) := ⟨pow_ne_zero _ (hp i).pos.ne'⟩
  have : Finite (⨁ i, ZMod (p i ^ e i)) := Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm
  have hrk : finrank ℤ G = r := by
    rw [eqv.toIntLinearEquiv.finrank_eq, finrank, rank_prod_of_hasRankNullity,
      rank_eq_zero_of_finite ℤ (⨁ i, ZMod (p i ^ e i)), add_zero]
    simp
  rw [eqv.index_range_nsmulAddMonoidHom,
    ← AddSubgroup.card_map_of_injective (f := (eqv : G →+ (Fin r →₀ ℤ) × ⨁ i, ZMod (p i ^ e i)))
      eqv.injective,
    eqv.map_ker_nsmulAddMonoidHom, hrk, nsmulAddMonoidHom_range_prod,
    AddSubgroup.index_prod, AddSubgroup.index_range_nsmul, AddSubgroup.index_range,
    nsmulAddMonoidHom_ker_prod, Nat.card_congr (AddSubgroup.prodEquiv _ _).toEquiv, Nat.card_prod]
  simp [hn]

open Module in
/-- The order of the group of `n`-th power classes of a finitely generated commutative group
`G` is `n ^ rank G * #G[n]`; multiplicative version of
`AddSubgroup.index_range_nsmul_of_isAddFG`. -/
theorem CommGroup.card_modPow (G : Type*) [CommGroup G] [IsMulFG G] {n : ℕ} (hn : n ≠ 0) :
    Nat.card (G ⧸ (powMonoidHom n : G →* G).range) =
      n ^ finrank ℤ (Additive G) * Nat.card (powMonoidHom n : G →* G).ker := by
  have hrange : (powMonoidHom n : G →* G).range =
      AddSubgroup.toSubgroup' (nsmulAddMonoidHom (α := Additive G) n).range := by
    ext x
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨Additive.ofMul y, hy⟩, fun ⟨y, hy⟩ ↦ ⟨y.toMul, hy⟩⟩
  have hker : (powMonoidHom n : G →* G).ker =
      AddSubgroup.toSubgroup' (nsmulAddMonoidHom (α := Additive G) n).ker := by
    ext x
    exact Iff.rfl
  rw [hrange, hker, ← Subgroup.index_eq_card]
  exact AddSubgroup.index_range_nsmul_of_isAddFG (Additive G) hn

/-- In a domain of characteristic `≠ 2`, the `2`-torsion of the unit group is `{1, -1}`. -/
theorem Units.card_ker_powMonoidHom_two (R : Type*) [CommRing R] [IsDomain R]
    (h2 : ringChar R ≠ 2) :
    Nat.card ((powMonoidHom 2 : Rˣ →* Rˣ).ker) = 2 := by
  have hker : (powMonoidHom 2 : Rˣ →* Rˣ).ker = Subgroup.zpowers (-1 : Rˣ) := by
    ext x
    rw [MonoidHom.mem_ker, powMonoidHom_apply]
    constructor
    · intro hx
      have : (x : R) * x = 1 := by
        rw [← Units.val_mul, ← sq, hx, Units.val_one]
      rcases mul_self_eq_one_iff.mp this with h | h
      · exact ⟨0, by ext; simp [h]⟩
      · exact ⟨1, by ext; simp [h]⟩
    · rintro ⟨k, rfl⟩
      calc ((-1 : Rˣ) ^ k) ^ 2 = ((-1 : Rˣ) ^ 2) ^ k := by group
        _ = 1 := by simp
  rw [hker, Nat.card_zpowers, orderOf_neg_one, ite_eq_right h2]

open Module in
/-- The order of `Rˣ/(Rˣ)²` for a domain `R` of characteristic `≠ 2` with finitely generated
unit group: `2 ^ (r + 1)`, where `r` is the rank of `Rˣ`. -/
theorem Units.card_modPow_two (R : Type*) [CommRing R] [IsDomain R] [IsMulFG Rˣ]
    (h2 : ringChar R ≠ 2) :
    Nat.card (Units.ModPow R 2) = 2 ^ (finrank ℤ (Additive Rˣ) + 1) := by
  rw [CommGroup.card_modPow Rˣ two_ne_zero, Units.card_ker_powMonoidHom_two R h2, pow_succ]

open Module in
/-- A nontrivial finitely generated torsion-free commutative group of rank at most `1` is
infinite cyclic: it is free (over the PID `ℤ`) of rank exactly `1`. -/
theorem AddCommGroup.nonempty_addEquiv_int_of_finrank_le_one {G : Type*} [AddCommGroup G]
    [IsAddFG G] [HasUniqueDiv G] [Nontrivial G] (h : Module.finrank ℤ G ≤ 1) :
    Nonempty (G ≃+ ℤ) := by
  have hfin : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.mpr ‹_›
  have h1 : Module.finrank ℤ G = 1 := le_antisymm h Module.finrank_pos
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ G) = 1 := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, h1]
  obtain ⟨u⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp hcard
  exact ⟨((Module.Free.chooseBasis ℤ G).equiv (Basis.singleton Unit ℤ)
    (Equiv.equivPUnit _)).toAddEquiv⟩

namespace IsDedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K]

/-!
### `S`-units

`Set.unit S K` is the subgroup of `x : Kˣ` with `v x = 1` for all `v ∉ S`. Sending `x` to its
tuple of valuations at the primes *in* `S` gives a homomorphism to `ℤ^S` whose kernel is the
group of `∅`-units, i.e. `Rˣ`. When `S` is finite this exhibits `Set.unit S K` as an extension
of a subgroup of a free abelian group of finite rank by `Rˣ`.
-/

variable (S : Set (HeightOneSpectrum R))

/-- The tuple of `v`-adic valuations of an `S`-unit at the primes `v ∈ S`. -/
noncomputable def sUnitValuation : S.unit K →* (S → Multiplicative ℤ) where
  toFun x v := (v : HeightOneSpectrum R).valuationOfNeZero (x : Kˣ)
  map_one' := funext fun _ ↦ map_one _
  map_mul' x y := by simp only [Subgroup.coe_mul, map_mul]; rfl

@[simp]
lemma sUnitValuation_apply (x : S.unit K) (v : S) :
    sUnitValuation K S x v = (v : HeightOneSpectrum R).valuationOfNeZero (x : Kˣ) :=
  rfl

/-- The kernel of `IsDedekindDomain.sUnitValuation` consists of the `∅`-units, i.e. of the units of
`R`. -/
theorem ker_sUnitValuation :
    (sUnitValuation K S).ker =
      ((∅ : Set (HeightOneSpectrum R)).unit K).subgroupOf (S.unit K) := by
  ext x
  simp only [MonoidHom.mem_ker, funext_iff, Pi.one_apply, sUnitValuation_apply,
    Subgroup.mem_subgroupOf]
  refine ⟨fun hx v _ ↦ ?_, fun hx v ↦ ?_⟩
  · by_cases hv : v ∈ S
    · simpa using v.valuationOfNeZero_eq_iff.mp (hx ⟨v, hv⟩)
    · exact x.property v hv
  · exact v.val.valuationOfNeZero_eq_iff.mpr (by simpa using hx v.val (Set.notMem_empty _))

variable (R) in
/-- The `∅`-units of `K` are the units of `R`. -/
noncomputable def unitsEquivEmptyUnit : Rˣ ≃* (∅ : Set (HeightOneSpectrum R)).unit K :=
  let e₁ : R ≃ₐ[R] (⊥ : Subalgebra R K) :=
    (Algebra.botEquivOfInjective (IsFractionRing.injective R K)).symm
  let e₂ : (⊥ : Subalgebra R K) ≃ₐ[R] (∅ : Set (HeightOneSpectrum R)).integer K :=
    Subalgebra.equivOfEq _ _ (IsDedekindDomain.integer_empty R K).symm
  (Units.mapEquiv (e₁.trans e₂).toRingEquiv.toMulEquiv).trans (Set.unitEquivUnitsInteger _ K).symm

@[simp]
lemma coe_unitsEquivEmptyUnit (a : Rˣ) :
    ((unitsEquivEmptyUnit R K a : ↥((∅ : Set (HeightOneSpectrum R)).unit K)) : Kˣ) =
      Units.map (algebraMap R K : R →* K) a :=
  Units.ext rfl

variable {K} in
@[simp] lemma selmerGroup.coe_fromUnitLift_mk {n : ℕ} [Fact (0 < n)] (u : Rˣ) :
    (fromUnitLift (K := K) (u : Units.ModPow R n) : Units.ModPow K n) =
      Units.map (algebraMap R K : R →* K) u :=
  rfl

/-- Over a discrete valuation ring, every class in `L(∅, n)` comes from a unit: a representative
of valuation `n * k`, divided by the `n`-th power of an element of valuation `k`, is a unit.
Together with Mathlib's `IsDedekindDomain.selmerGroup.fromUnitLift_injective`, this makes
`IsDedekindDomain.selmerGroup.fromUnitLift` bijective. -/
theorem selmerGroup.fromUnitLift_surjective {B : Type*} [CommRing B]
    [IsDomain B] [IsDiscreteValuationRing B] {L : Type*} [Field L] [Algebra B L]
    [IsFractionRing B L] {n : ℕ} [Fact (0 < n)] :
    Function.Surjective (@fromUnitLift B _ _ L _ _ _ n _) := by
  intro ⟨x, hx⟩
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨k, hk⟩ :=
    mk_mem_selmerGroup_iff.mp hx (IsDiscreteValuationRing.maximalIdeal B) (Set.notMem_empty _)
  obtain ⟨w, hw⟩ :=
    (IsDiscreteValuationRing.maximalIdeal B).valuationOfNeZero_surjective L (.ofAdd k)
  obtain ⟨b, hb⟩ := IsDiscreteValuationRing.exists_unitsMap_eq_of_valuationOfNeZero_eq_one (A := B)
    (x := u * (w ^ n)⁻¹) (Multiplicative.toAdd.injective (by simp [hk, hw]))
  refine ⟨QuotientGroup.mk b, Subtype.ext ?_⟩
  rw [coe_fromUnitLift_mk, hb, Units.ModPow.mk_eq_mk_iff]
  exact ⟨w⁻¹, by rw [inv_pow]⟩

/-- **Dirichlet's `S`-unit theorem**, weak form: if `Rˣ` is finitely generated and `S` is finite,
then the group of `S`-units is finitely generated.

The map `IsDedekindDomain.sUnitValuation` has finitely generated image (a subgroup of the free
abelian group `ℤ^S` of finite rank) and kernel isomorphic to `Rˣ`
(`IsDedekindDomain.ker_sUnitValuation`, `IsDedekindDomain.unitsEquivEmptyUnit`), and an extension of
a finitely generated group by a finitely generated group is finitely generated
(`IsMulFG.of_ker_le_range`). -/
theorem isMulFG_sUnit [IsMulFG Rˣ] (hS : S.Finite) : IsMulFG (S.unit K) :=
  have : Finite S := hS.to_subtype
  have : IsMulFG ((∅ : Set (HeightOneSpectrum R)).unit K) :=
    (isMulFG_congr (unitsEquivEmptyUnit R K)).mp inferInstance
  .of_ker_le_range (Subgroup.inclusion (Set.unit_mono S.empty_subset))
    (sUnitValuation K S).rangeRestrict (by simp [ker_sUnitValuation])
    (sUnitValuation K S).rangeRestrict_surjective

/-!
### The rank of the `S`-unit group

Strengthening `IsDedekindDomain.isMulFG_sUnit`: if moreover the class group of `R` is finite,
then the rank of the `S`-unit group is exactly `rank Rˣ + |S|` (**Dirichlet's `S`-unit theorem**,
rank version, `IsDedekindDomain.finrank_sUnit`). The proof is rank-nullity for the additive form
`IsDedekindDomain.sUnitLog` of the valuation map `IsDedekindDomain.sUnitValuation`. Its kernel is
`Rˣ` (`IsDedekindDomain.sUnitLogKerEquiv`), and its range has full rank `|S|`
(`IsDedekindDomain.finrank_range_sUnitLog`): for each `v ∈ S`, some power `v ^ n` is principal
(`IsDedekindDomain.HeightOneSpectrum.exists_pow_eq_span`), and its generator is an `S`-unit whose
valuation vector is a nonzero multiple of the `v`-th standard basis vector
(`IsDedekindDomain.exists_single_mem_range_sUnitLog`).
-/

section Rank

open Module

/-- The logarithmic valuation map on `S`-units, with values in `ℤ ^ S`: the additive form of
`IsDedekindDomain.sUnitValuation`. This is the `S`-unit analogue of
`NumberField.Units.logEmbedding`. -/
noncomputable def sUnitLog : Additive (S.unit K) →ₗ[ℤ] (S → ℤ) :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun x w ↦ Multiplicative.toAdd (sUnitValuation K S (Additive.toMul x) w)
      map_zero' := by ext w; simp
      map_add' := fun x y ↦ by ext w; simp }

@[simp]
lemma sUnitLog_apply (x : Additive (S.unit K)) (w : S) :
    sUnitLog K S x w = Multiplicative.toAdd (sUnitValuation K S (Additive.toMul x) w) :=
  rfl

variable {K S} in
/-- The kernel of `IsDedekindDomain.sUnitLog` is the kernel of `IsDedekindDomain.sUnitValuation`,
i.e. the `∅`-units. -/
lemma mem_ker_sUnitLog_iff {x : Additive (S.unit K)} :
    x ∈ LinearMap.ker (sUnitLog K S) ↔ x.toMul ∈ (sUnitValuation K S).ker := by
  simp [funext_iff, -sUnitValuation_apply]

/-- The kernel of `IsDedekindDomain.sUnitLog` is (additively) the unit group of `R`. -/
noncomputable def sUnitLogKerEquiv : ↥(LinearMap.ker (sUnitLog K S)) ≃ₗ[ℤ] Additive Rˣ :=
  have ekermul : ↥(MonoidHom.ker (sUnitValuation K S)) ≃* Rˣ :=
    ((unitsEquivEmptyUnit R K).trans <|
      ((Subgroup.subgroupOfEquivOfLe (Set.unit_mono S.empty_subset)).symm.trans
        (MulEquiv.subgroupCongr (ker_sUnitValuation K S)).symm)).symm
  AddEquiv.toIntLinearEquiv <|
    AddEquiv.trans
      { toFun := fun x ↦ Additive.ofMul
          (⟨Additive.toMul x.val, mem_ker_sUnitLog_iff.mp x.prop⟩ :
            ↥(MonoidHom.ker (sUnitValuation K S)))
        invFun := fun y ↦ ⟨Additive.ofMul ((Additive.toMul y : _) : S.unit K),
          mem_ker_sUnitLog_iff.mpr (Additive.toMul y).prop⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
      (MulEquiv.toAdditive ekermul)

variable [Finite (ClassGroup R)]

/-- The range of `IsDedekindDomain.sUnitLog` contains a nonzero multiple of the standard basis
vector at `v`: as the class group of `R` is finite, some power of `v` is principal, and its
generator is an `S`-unit whose valuation vector is supported at `v`. -/
lemma exists_single_mem_range_sUnitLog [DecidableEq S] (v : S) :
    ∃ n ≠ 0, Pi.single v n ∈ LinearMap.range (sUnitLog K S) := by
  classical
  obtain ⟨h, π, hpos, hπ0, hπ⟩ := (v : HeightOneSpectrum R).exists_pow_eq_span
  have hπK : algebraMap R K π ≠ 0 := IsFractionRing.to_map_eq_zero_iff.not.mpr hπ0
  refine ⟨-(h : ℤ), by lia, .ofMul ⟨Units.mk0 _ hπK, fun w hw ↦
    valuation_algebraMap_eq_one_of_pow_eq_span (fun hc : w = v ↦ hw (hc ▸ v.prop)) hπ⟩,
    funext fun w ↦ ?_⟩
  simp [valuation_eq_exp_neg_count _ hπK, count_spanSingleton_algebraMap_of_pow_eq_span K hπ,
    Pi.single_apply, Subtype.ext_iff, eq_comm (a := w.val), neg_ite]

/-- The range of `IsDedekindDomain.sUnitLog` has full rank `|S|`: it contains a nonzero multiple of
each standard basis vector, by `IsDedekindDomain.exists_single_mem_range_sUnitLog`. For infinite
`S` both sides are `0`. -/
lemma finrank_range_sUnitLog : finrank ℤ (LinearMap.range (sUnitLog K S)) = S.ncard := by
  classical
  rw [← Nat.card_coe_set_eq]
  exact Submodule.finrank_eq_card_of_forall_exists_single_mem (exists_single_mem_range_sUnitLog K S)

/-- **Dirichlet's `S`-unit theorem**, rank version: if the class group of `R` is finite, `Rˣ` is
finitely generated and `S` is finite, then the `S`-unit group has rank `rank Rˣ + |S|`. -/
theorem finrank_sUnit [IsMulFG Rˣ] (hS : S.Finite) :
    finrank ℤ (Additive (S.unit K)) = finrank ℤ (Additive Rˣ) + S.ncard := by
  have := isMulFG_sUnit K S hS
  rw [← (sUnitLog K S).finrank_range_add_finrank_ker, finrank_range_sUnitLog K S,
    (sUnitLogKerEquiv K S).finrank_eq, add_comm]

end Rank

/-!
### The fundamental exact sequence
-/

variable (S : Set (HeightOneSpectrum R)) (n : ℕ)

/-- The class of an `S`-unit lies in the Selmer group `K(S,n)`. -/
noncomputable def sUnitToSelmer : S.unit K →* K⟮S, n⟯ where
  toFun x := ⟨QuotientGroup.mk (x : Kˣ),
    mk_mem_selmerGroup_iff.mpr fun v hv ↦ by simp [x.property v hv]⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
lemma coe_sUnitToSelmer (x : S.unit K) :
    (sUnitToSelmer K S n x : Units.ModPow K n) = QuotientGroup.mk (x : Kˣ) :=
  rfl

/-- The left-hand map of the fundamental exact sequence: an `S`-unit modulo `n`-th powers of
`S`-units maps to the Selmer group `K(S,n)`. -/
noncomputable def sUnitModPowToSelmer :
    (S.unit K ⧸ (powMonoidHom n : S.unit K →* S.unit K).range) →* K⟮S, n⟯ :=
  QuotientGroup.lift _ (sUnitToSelmer K S n) <| by
    rintro _ ⟨x, rfl⟩
    refine Subtype.ext ?_
    exact (QuotientGroup.eq_one_iff _).mpr ⟨(x : Kˣ), rfl⟩

/-- The class of `u` lies in the Selmer group `K(S,n)` exactly when
the principal fractional ideal `(u)` of the `S`-integers is `n`-divisible. -/
lemma mem_selmerGroup_iff_unitsNDivisible {u : Kˣ} :
    (u : Units.ModPow K n) ∈ K⟮S, n⟯ ↔ u ∈ unitsNDivisible (S.integer K) K n := by
  rw [mk_mem_selmerGroup_iff, mem_unitsNDivisible,
    ← (SInteger.heightOneSpectrumEquiv K S).forall_congr_right, Subtype.forall]
  refine forall₂_congr fun v hv ↦ ?_
  rw [← SInteger.valuation_heightOneSpectrumEquiv K S ⟨v, hv⟩,
    valuation_eq_exp_neg_count _ u.ne_zero, WithZero.log_exp, Int.dvd_neg]

/-- The surjection from the `n`-divisible units onto the Selmer group. -/
noncomputable def selmerGroupFromUnits : unitsNDivisible (S.integer K) K n →* K⟮S, n⟯ :=
  (QuotientGroup.mk' (powMonoidHom n : Kˣ →* Kˣ).range).restrict
    fun _ ↦ (mem_selmerGroup_iff_unitsNDivisible K S n).mpr

@[simp] lemma coe_selmerGroupFromUnits (u : unitsNDivisible (S.integer K) K n) :
    (selmerGroupFromUnits K S n u : Units.ModPow K n) = QuotientGroup.mk (u : Kˣ) := rfl

lemma selmerGroupFromUnits_surjective :
    Function.Surjective (selmerGroupFromUnits K S n) := by
  intro ⟨c, hc⟩
  induction c using QuotientGroup.induction_on with
  | H u =>
    exact ⟨⟨u, (mem_selmerGroup_iff_unitsNDivisible K S n).mp hc⟩, rfl⟩

/-- The kernel of `IsDedekindDomain.selmerGroupFromUnits` is contained in that of the `n`-th-root
class map: an `n`-th power has principal `n`-th root. -/
lemma ker_selmerGroupFromUnits_le [NeZero n] :
    (selmerGroupFromUnits K S n).ker ≤ (nthRootClass (S.integer K) K n).ker := by
  intro u hu
  rw [MonoidHom.mem_ker] at hu ⊢
  have : (QuotientGroup.mk (u : Kˣ) : Units.ModPow K n) = 1 := congr(Subtype.val $hu)
  obtain ⟨w, hw⟩ := Units.ModPow.mk_eq_one_iff.mp this
  exact (nthRootClass_eq_one_iff (NeZero.ne n)).mpr ⟨1, w, by rwa [map_one, one_mul]⟩

/-- The right-hand map of the fundamental exact sequence: a Selmer class is sent to the ideal
class of the `n`-th root of the principal ideal `(u)` of any representative `u`, in the class
group of the ring of `S`-integers. Obtained by descending `FractionalIdeal.nthRootClass` along
`IsDedekindDomain.selmerGroupFromUnits`. -/
noncomputable def toSClassGroup [NeZero n] : K⟮S, n⟯ →* ClassGroup (S.integer K) :=
  (selmerGroupFromUnits K S n).liftOfSurjective (selmerGroupFromUnits_surjective K S n)
    ⟨nthRootClass (S.integer K) K n, ker_selmerGroupFromUnits_le K S n⟩

lemma toSClassGroup_selmerGroupFromUnits [NeZero n] (u : unitsNDivisible (S.integer K) K n) :
    toSClassGroup K S n (selmerGroupFromUnits K S n u) = nthRootClass (S.integer K) K n u :=
  MonoidHom.liftOfRightInverse_comp_apply ..

/-- Exactness of the fundamental exact sequence in the middle: a Selmer class has trivial
`n`-th-root ideal class exactly when it is represented by an `S`-unit. -/
theorem ker_toSClassGroup [NeZero n] :
    (toSClassGroup K S n).ker = (sUnitToSelmer K S n).range := by
  ext x
  obtain ⟨u, rfl⟩ := selmerGroupFromUnits_surjective K S n x
  rw [MonoidHom.mem_ker, toSClassGroup_selmerGroupFromUnits, nthRootClass_eq_one_iff (NeZero.ne n)]
  simp only [MonoidHom.mem_range, Subtype.ext_iff, coe_sUnitToSelmer, coe_selmerGroupFromUnits,
    eq_comm (b := (QuotientGroup.mk (u : Kˣ) : Units.ModPow K n)), Units.ModPow.mk_eq_mk_iff]
  refine (S.unitEquivUnitsInteger K).symm.toEquiv.exists_congr fun a ↦ exists_congr fun w ↦ ?_
  simp [Units.ext_iff]

/-- Exactness of the fundamental exact sequence on the right: the image of
`IsDedekindDomain.toSClassGroup` is the `n`-torsion of the class group of the `S`-integers.
(Surjectivity onto the full class group fails in general.) -/
theorem range_toSClassGroup [NeZero n] :
    (toSClassGroup K S n).range =
      (powMonoidHom n : ClassGroup (S.integer K) →* ClassGroup (S.integer K)).ker := by
  have h : (toSClassGroup K S n).comp (selmerGroupFromUnits K S n) =
      nthRootClass (S.integer K) K n :=
    MonoidHom.ext (toSClassGroup_selmerGroupFromUnits K S n)
  rw [← range_nthRootClass (S.integer K) K (NeZero.ne n), ← h, MonoidHom.range_comp,
    MonoidHom.range_eq_top_of_surjective _ (selmerGroupFromUnits_surjective K S n),
    ← MonoidHom.range_eq_map]

/-!
### Finiteness
-/

/-- **The Selmer group `K(S,n)` is finite**, provided that the class group of `R` is finite, that
`Rˣ` is finitely generated, that `S` is finite and that `n ≠ 0`.

The image of `IsDedekindDomain.sUnitModPowToSelmer` is finite, since its source is the quotient of a
finitely generated commutative group (`IsDedekindDomain.isMulFG_sUnit`) by its `n`-th powers
(`Subgroup.finiteIndex_range_powMonoidHom_of_fg`). By `IsDedekindDomain.ker_toSClassGroup` that
image is the kernel of `IsDedekindDomain.toSClassGroup`, whose target `ClassGroup (S.integer K)` is
finite by `IsDedekindDomain.SInteger.finite_classGroup`. -/
theorem finite_selmerGroup [Finite (ClassGroup R)] [IsMulFG Rˣ] (hS : S.Finite) [NeZero n] :
    Finite K⟮S, n⟯ := by
  have := isMulFG_sUnit K S hS
  have hker : Finite (toSClassGroup K S n).ker := by
    rw [ker_toSClassGroup, ← (QuotientGroup.range_lift _ : (sUnitModPowToSelmer K S n).range = _)]
    have := Subgroup.finiteIndex_range_powMonoidHom_of_fg (S.unit K) (NeZero.ne n)
    exact Finite.Set.finite_range _
  have hquot : Finite (K⟮S, n⟯ ⧸ (toSClassGroup K S n).ker) :=
    .of_injective _ (QuotientGroup.kerLift_injective (toSClassGroup K S n))
  exact Finite.of_subgroup_quotient (toSClassGroup K S n).ker

/-!
### Trivial class group: the Selmer group is a quotient of the unit square classes
-/

/-- If the class group of the `S`-integers is trivial, every Selmer class is the class of an
`S`-unit: the fundamental exact sequence collapses on the right. -/
theorem sUnitToSelmer_surjective [NeZero n] [Subsingleton (ClassGroup (S.integer K))] :
    Function.Surjective (sUnitToSelmer K S n) := fun x ↦ by
  have hx : x ∈ (sUnitToSelmer K S n).range := by
    rw [← ker_toSClassGroup, MonoidHom.mem_ker]
    exact Subsingleton.elim _ _
  exact hx

/-- **The Selmer group bound from a trivial class group**: if the class group of the
`S`-integers is trivial, then `K(S,n)` is a quotient of `𝒪_S^× / (𝒪_S^×)ⁿ`, so its order is
bounded by that of the latter group. -/
theorem card_selmerGroup_le [NeZero n] [IsMulFG Rˣ] (hS : S.Finite)
    [Subsingleton (ClassGroup (S.integer K))] :
    Nat.card K⟮S, n⟯ ≤ Nat.card (S.unit K ⧸ (powMonoidHom n : S.unit K →* S.unit K).range) := by
  have := isMulFG_sUnit K S hS
  have := Subgroup.finiteIndex_range_powMonoidHom_of_fg (S.unit K) (NeZero.ne n)
  refine Nat.card_le_card_of_surjective (sUnitModPowToSelmer K S n) fun x ↦ ?_
  obtain ⟨u, hu⟩ := sUnitToSelmer_surjective K S n x
  exact ⟨QuotientGroup.mk u, hu⟩

/-- **The everywhere-unramified Selmer group bound**: if `R` has trivial class group and
finitely generated units, then `K(∅,n)` is at most as large as `Rˣ/(Rˣ)ⁿ`. -/
theorem card_selmerGroup_empty_le [NeZero n] [IsMulFG Rˣ] [Subsingleton (ClassGroup R)] :
    Nat.card K⟮(∅ : Set (HeightOneSpectrum R)), n⟯ ≤ Nat.card (Units.ModPow R n) := by
  refine (card_selmerGroup_le K ∅ n Set.finite_empty).trans_eq ?_
  exact Nat.card_congr (QuotientGroup.congr _ _ _
    ((unitsEquivEmptyUnit K (R := R)).symm.map_range_powMonoidHom n)).toEquiv

/-!
### Number fields

For the ring of integers of a number field both hypotheses are theorems of Mathlib, so the
finiteness of `K(S,n)` holds for every finite `S` and every `n ≠ 0`.
-/

section NumberField

open NumberField

variable (F : Type*) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) (n : ℕ)

/-- The Selmer group `K(S,n)` of a number field is finite for `S` finite and `n ≠ 0`. -/
theorem finite_selmerGroup_of_numberField [NeZero n] (hS : S.Finite) : Finite F⟮S, n⟯ :=
  finite_selmerGroup F S n hS

open Module in
/-- **Dirichlet's `S`-unit theorem** for number fields, rank version: the group of `S`-units of
a number field `F` has rank `rank F + |S|`, where `rank F = r₁ + r₂ - 1` is the unit rank. -/
theorem finrank_sUnit_of_numberField (hS : S.Finite) :
    finrank ℤ (Additive (S.unit F)) = NumberField.Units.rank F + S.ncard := by
  rw [finrank_sUnit F S hS, NumberField.Units.finrank_eq]

end NumberField

end IsDedekindDomain

end

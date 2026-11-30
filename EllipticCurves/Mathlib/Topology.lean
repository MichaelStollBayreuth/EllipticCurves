/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Algebra.IsUniformGroup.Defs
public import Mathlib.Topology.UniformSpace.Cauchy

import Mathlib.Topology.Algebra.IsUniformGroup.Basic

/-!
# Topology

Two general facts of topology and topological algebra:

* `totallyBounded_univ_of_forall_mem_nhds_one`: a uniform group in which every neighbourhood
  of `1` contains a subgroup of finite index is totally bounded (with its additive version
  `totallyBounded_univ_of_forall_mem_nhds_zero`);
* `IsCompact.exists_finite_forall_exists_of_eventually`: on a compact set, witnesses that work
  locally can be chosen from a finite set.
-/

@[expose] public section

open Topology

/-- A uniform group in which every neighbourhood of `1` contains a subgroup of finite index is
totally bounded: finitely many cosets of that subgroup cover it. -/
@[to_additive /-- A uniform additive group in which every neighbourhood of `0` contains a
subgroup of finite index is totally bounded: finitely many cosets of that subgroup cover it. -/]
theorem totallyBounded_univ_of_forall_mem_nhds_one {G : Type*} [Group G]
    [UniformSpace G] [IsUniformGroup G]
    (h : ∀ U ∈ 𝓝 (1 : G), ∃ H : Subgroup G, H.FiniteIndex ∧ (H : Set G) ⊆ U) :
    TotallyBounded (Set.univ : Set G) := by
  refine totallyBounded_iff_subset_finite_iUnion_nhds_one.mpr fun U hU ↦ ?_
  obtain ⟨H, _, hHU⟩ := h U hU
  refine ⟨Set.range fun q : G ⧸ H ↦ q.out, Set.finite_range _, fun x _ ↦ ?_⟩
  obtain ⟨y, hy⟩ := QuotientGroup.mk_out_eq_mul H x
  refine Set.mem_iUnion₂.mpr ⟨_, Set.mem_range_self (x : G ⧸ H), ?_⟩
  exact hy ▸ Set.mem_smul_set.mpr ⟨y⁻¹, hHU (inv_mem y.prop), by simp⟩

/-- If every point `x` of a compact set `s` has a witness `a` for which `r y a` holds for all `y`
of `s` near `x`, then finitely many witnesses serve all points of `s`. -/
theorem IsCompact.exists_finite_forall_exists_of_eventually {X α : Type*}
    [TopologicalSpace X] {s : Set X} (hs : IsCompact s) {r : X → α → Prop}
    (h : ∀ x ∈ s, ∃ a, ∀ᶠ y in 𝓝[s] x, r y a) :
    ∃ P : Set α, P.Finite ∧ ∀ x ∈ s, ∃ a ∈ P, r x a := by
  refine hs.induction_on (p := fun t ↦ ∃ P : Set α, P.Finite ∧ ∀ x ∈ t, ∃ a ∈ P, r x a)
    ⟨∅, by simp⟩ (fun _ _ hst ↦ .imp fun _ hP ↦ ⟨hP.1, fun x hx ↦ hP.2 x (hst hx)⟩)
    (fun _ _ ⟨P, hP, hPs⟩ ⟨Q, hQ, hQt⟩ ↦ ⟨P ∪ Q, hP.union hQ, ?_⟩) fun x hx ↦ ?_
  · grind
  · obtain ⟨a, ha⟩ := h x hx
    exact ⟨_, ha, {a}, Set.finite_singleton a, fun _ hy ↦ ⟨a, rfl, hy⟩⟩

end

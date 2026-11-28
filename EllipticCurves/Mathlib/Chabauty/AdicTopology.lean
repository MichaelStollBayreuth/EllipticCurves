/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
-- Vendored from the Chabauty project (`Chabauty/ForMathlib/AdicTopology.lean`).

module

public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import Mathlib.Topology.Algebra.TopologicallyNilpotent

import EllipticCurves.Mathlib.Topology

/-!
# Additions to the `IsAdic` API

Consequences of `IsAdic I` for a topological ring: the topology is linear, and elements
of `I` are topologically nilpotent. These are the `IsAdic` counterparts of
`Ideal.isLinearTopology` and `WithIdeal.isTopologicallyNilpotent_of_mem`.

For a local ring whose topology is the adic topology of its maximal ideal, recorded as an
instance `Fact (IsAdic (maximalIdeal R))` (the standing hypothesis of the `p`-adic kit under
`EllipticCurves.Mathlib.Chabauty`), the linear and nonarchimedean structures become instances,
and the maximal ideal is closed (`IsLocalRing.isClosed_maximalIdeal`).

A ring with the `I`-adic topology whose quotients `A ⧸ I ^ n` are finite is totally bounded
(`IsAdic.totallyBounded_univ`).
-/

@[expose] public section

/-- A ring with the `I`-adic topology is totally bounded when all quotients `A ⧸ I ^ n` are
finite: the ideals `I ^ n` are a basis of neighbourhoods of `0` consisting of subgroups of finite
index. -/
theorem IsAdic.totallyBounded_univ {A : Type*} [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] {I : Ideal A} (hI : IsAdic I) (hfin : ∀ n, Finite (A ⧸ I ^ n)) :
    TotallyBounded (Set.univ : Set A) := by
  refine totallyBounded_univ_of_forall_mem_nhds_zero fun U hU ↦ ?_
  obtain ⟨n, -, hn⟩ := hI.hasBasis_nhds_zero.mem_iff.mp hU
  have : Finite (A ⧸ (I ^ n).toAddSubgroup) := hfin n
  exact ⟨(I ^ n).toAddSubgroup, AddSubgroup.finiteIndex_of_finite_quotient, hn⟩

variable {R : Type*} [CommRing R] [TopologicalSpace R] {I : Ideal R}

/-- A ring with the `I`-adic topology is linearly topologized. -/
theorem IsAdic.isLinearTopology (hI : IsAdic I) : IsLinearTopology R R :=
  IsLinearTopology.mk_of_hasBasis _ hI.hasBasis_nhds_zero

/-- A ring with an adic topology is nonarchimedean. -/
theorem IsAdic.nonarchimedeanRing (hI : IsAdic I) : NonarchimedeanRing R := by
  simp only [IsAdic] at hI
  subst hI
  exact I.nonarchimedean

/-- In a ring with the `I`-adic topology, the powers of `I` are open. -/
theorem IsAdic.isOpen_pow (hI : IsAdic I) (n : ℕ) :
    IsOpen ((I ^ n : Ideal R) : Set R) := by
  simp only [IsAdic] at hI
  subst hI
  let : TopologicalSpace R := I.adicTopology
  exact (I.openAddSubgroup n).isOpen'

/-- In a ring with the `I`-adic topology, the powers of `I` are closed. -/
theorem IsAdic.isClosed_pow (hI : IsAdic I) (n : ℕ) :
    IsClosed ((I ^ n : Ideal R) : Set R) := by
  have hopen := hI.isOpen_pow n
  simp only [IsAdic] at hI
  subst hI
  let : TopologicalSpace R := I.adicTopology
  have : NonarchimedeanRing R := I.nonarchimedean
  exact AddSubgroup.isClosed_of_isOpen (I ^ n).toAddSubgroup hopen

/-- In a ring with the `I`-adic topology, elements of `I` are topologically nilpotent. -/
theorem IsAdic.isTopologicallyNilpotent_of_mem (hI : IsAdic I) {a : R} (ha : a ∈ I) :
    IsTopologicallyNilpotent a := by
  suffices ∀ m : ℕ, ∃ n₀, ∀ n, n₀ ≤ n → a ^ n ∈ I ^ m by
    simpa [IsTopologicallyNilpotent, hI.hasBasis_nhds_zero.tendsto_right_iff]
  exact fun m ↦ ⟨m, fun n hn ↦ Ideal.pow_le_pow_right hn (Ideal.pow_mem_pow ha _)⟩

open Filter Topology in
/-- In an `I`-adic ring, a family lying in growing powers of `I` (the exponents tending to
`∞`) tends to `0`. -/
theorem IsAdic.tendsto_zero_of_mem_pow (hI : IsAdic I) {γ : Type*} {l : Filter γ}
    {g : γ → R} {e : γ → ℕ} (hg : ∀ i, g i ∈ I ^ e i) (he : Tendsto e l atTop) :
    Tendsto g l (𝓝 0) := by
  rw [hI.hasBasis_nhds_zero.tendsto_right_iff]
  intro k _
  filter_upwards [he.eventually_ge_atTop k] with i hi
  exact Ideal.pow_le_pow_right hi (hg i)

namespace IsLocalRing

variable [IsLocalRing R] [Fact (IsAdic (maximalIdeal R))]

instance instIsLinearTopology : IsLinearTopology R R :=
  (Fact.out : IsAdic (maximalIdeal R)).isLinearTopology

instance instNonarchimedeanRing : NonarchimedeanRing R :=
  (Fact.out : IsAdic (maximalIdeal R)).nonarchimedeanRing

theorem isClosed_maximalIdeal : IsClosed (maximalIdeal R : Set R) := by
  simpa using (Fact.out : IsAdic (maximalIdeal R)).isClosed_pow 1

end IsLocalRing

end

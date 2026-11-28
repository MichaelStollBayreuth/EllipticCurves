/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

public import Mathlib.Data.Finsupp.Weight

/-!
# Additions to the `Finsupp` API

Facts about finitely supported functions `σ →₀ ℕ` (multi-indices) and their degree
`Finsupp.degree`, for Mathlib's `Mathlib/Data/Finsupp/Weight.lean` and
`Mathlib/Algebra/BigOperators/Finsupp/Basic.lean`.
-/

@[expose] public section

namespace Finsupp

open Finset

theorem prod_pow_eq_pow_degree {σ M : Type*} [CommMonoid M] (d : σ →₀ ℕ) (c : M) :
    (d.prod fun _ k ↦ c ^ k) = c ^ d.degree := by
  rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, ← degree_apply]

/-- A product `∏ a, g a ^ m a` is a product without exponents, over the pairs `⟨a, i⟩` with
`i < m a`, i.e. over `m` read as a multiset. -/
@[to_additive /-- A sum `∑ a, m a • g a` is a sum without multiplicities, over the pairs
`⟨a, i⟩` with `i < m a`, i.e. over `m` read as a multiset. -/]
theorem prod_pow_eq_prod_sigma {α M : Type*} [CommMonoid M] (m : α →₀ ℕ) (g : α → M) :
    (m.prod fun a e ↦ g a ^ e) = ∏ x ∈ m.support.sigma fun a ↦ range (m a), g x.1 := by
  simp [prod_sigma, Finsupp.prod]

/-- The pairs `⟨a, i⟩` with `i < m a`, i.e. `m` read as a multiset, are `m.degree` many. -/
theorem card_sigma_range_eq_degree {α : Type*} (m : α →₀ ℕ) :
    #(m.support.sigma fun a ↦ range (m a)) = m.degree := by
  simp [card_sigma, degree_apply]

end Finsupp

end

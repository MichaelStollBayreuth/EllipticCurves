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
`Finsupp.degree`, for Mathlib's `Mathlib/Data/Finsupp/Weight.lean`.
-/

@[expose] public section

namespace Finsupp

theorem prod_pow_eq_pow_degree {σ M : Type*} [CommMonoid M] (d : σ →₀ ℕ) (c : M) :
    (d.prod fun _ k ↦ c ^ k) = c ^ d.degree := by
  rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, ← degree_apply]

theorem prod_single_add_pow {ι M : Type*} [CommMonoid M] (c : ι → M) (s : ι) (n : ℕ)
    (m : ι →₀ ℕ) :
    (single s n + m).prod (fun s e ↦ c s ^ e) = c s ^ n * m.prod fun s e ↦ c s ^ e := by
  rw [prod_add_index' (fun a ↦ pow_zero (c a)) (fun a b₁ b₂ ↦ pow_add (c a) b₁ b₂),
    prod_single_index (h := fun s e ↦ c s ^ e) (pow_zero (c s))]

end Finsupp

end

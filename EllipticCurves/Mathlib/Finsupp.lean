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

end Finsupp

end

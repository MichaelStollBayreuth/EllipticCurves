/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.Multiplicity

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Units in a local ring of prescribed residue characteristic

In a local ring `O` whose maximal ideal contains a prime `p` (equivalently, of residue
characteristic `p`), every integer prime to `p` is a unit
(`IsLocalRing.isUnit_natCast_of_not_dvd`), so a nonzero integer `n` is `p ^ v_p(n)` times a unit
(`IsLocalRing.exists_natCast_eq_pow_multiplicity_mul_unit`). A general fact about units of a
local ring completes it: the elements of `1 + 𝔪` are units
(`IsLocalRing.isUnit_of_sub_one_mem_maximalIdeal`). A prime in the maximal ideal exists when the
residue field is finite (`IsLocalRing.exists_prime_natCast_mem_maximalIdeal`).
-/

@[expose] public section

namespace IsLocalRing

variable {O : Type*} [CommRing O] [IsLocalRing O] {p : ℕ}

variable (O) in
/-- The residue characteristic of a local ring with finite residue field: a prime number lying in
the maximal ideal. -/
theorem exists_prime_natCast_mem_maximalIdeal [Finite (ResidueField O)] :
    ∃ p : ℕ, p.Prime ∧ (p : O) ∈ maximalIdeal O :=
  ⟨ringChar (ResidueField O), CharP.prime_ringChar _, by
    rw [← residue_eq_zero_iff, map_natCast, ringChar.Nat.cast_ringChar]⟩

/-- Integers prime to `p` are units in a local ring whose maximal ideal contains `p`
(equivalently, of residue characteristic `p`). -/
theorem isUnit_natCast_of_not_dvd (hp : p.Prime) (hpmem : (p : O) ∈ maximalIdeal O) {n : ℕ}
    (hn : ¬ p ∣ n) : IsUnit (n : O) := by
  by_contra hu
  have hmem : (n : O) ∈ maximalIdeal O := hu
  obtain ⟨a, b, hab⟩ := (hp.coprime_iff_not_dvd.mpr hn).symm.cast (R := O)
  have h1 : (1 : O) ∈ maximalIdeal O := by
    rw [← hab]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hmem) (Ideal.mul_mem_left _ _ hpmem)
  exact (maximalIdeal.isMaximal O).ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)

/-- In a local ring whose maximal ideal contains the prime `p`, a nonzero natural number `n` is
`p ^ v_p(n)` times a unit. -/
theorem exists_natCast_eq_pow_multiplicity_mul_unit (hp : p.Prime)
    (hpmem : (p : O) ∈ maximalIdeal O) {n : ℕ} (hn : n ≠ 0) :
    ∃ u : Oˣ, (n : O) = p ^ multiplicity p n * u := by
  obtain ⟨m, hm, hpm⟩ :=
    (Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one, hn.bot_lt⟩).exists_eq_pow_mul_and_not_dvd
  obtain ⟨u, hu⟩ := isUnit_natCast_of_not_dvd hp hpmem hpm
  exact ⟨u, by rw [hu, ← Nat.cast_pow, ← Nat.cast_mul, ← hm]⟩

/-- An element of `1 + 𝔪` in a local ring is a unit. -/
theorem isUnit_of_sub_one_mem_maximalIdeal {u : O} (h : u - 1 ∈ maximalIdeal O) : IsUnit u :=
  sub_sub_cancel 1 u ▸ isUnit_one_sub_self_of_mem_nonunits _ (by simpa using neg_mem h)

end IsLocalRing

end

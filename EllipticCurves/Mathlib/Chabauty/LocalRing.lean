/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
-- Vendored from the Chabauty project (`Chabauty/ForMathlib/LocalRing.lean`).

module

public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.Data.Nat.Prime.Basic

public import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Units in a local ring of prescribed residue characteristic

In a local ring `O` whose maximal ideal contains a prime `p` (equivalently, of residue
characteristic `p`), every integer prime to `p` is a unit
(`IsLocalRing.isUnit_natCast_of_not_dvd`), so a nonzero integer `n` is `p ^ v_p(n)` times a unit
(`IsLocalRing.exists_natCast_eq_pow_multiplicity_mul_unit`). Two general facts about units of a
local ring complete it: elements with distinct residues differ by a unit
(`IsLocalRing.isUnit_sub_of_residue_ne`), and the elements of `1 + 𝔪` are units
(`IsLocalRing.isUnit_of_sub_one_mem_maximalIdeal`).
-/

@[expose] public section

namespace IsLocalRing

variable {O : Type*} [CommRing O] [IsLocalRing O] {p : ℕ}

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

/-- In a local ring, elements with distinct residues differ by a unit. -/
theorem isUnit_sub_of_residue_ne {a b : O} (h : residue O a ≠ residue O b) : IsUnit (a - b) := by
  refine notMem_maximalIdeal.mp fun hmem ↦ h ?_
  have := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  rw [map_sub] at this
  exact sub_eq_zero.mp this

/-- An element of `1 + 𝔪` in a local ring is a unit. -/
theorem isUnit_of_sub_one_mem_maximalIdeal {u : O} (h : u - 1 ∈ maximalIdeal O) : IsUnit u :=
  sub_sub_cancel 1 u ▸ isUnit_one_sub_self_of_mem_nonunits _ (by simpa using neg_mem h)

end IsLocalRing

end

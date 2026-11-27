/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

public import Mathlib

/-!
# Integral models of Weierstrass curves over a local field

Let `K` be the fraction field of a Dedekind domain, `v` a height-one prime, and `K_v` the
completion. `WeierstrassCurve.Affine.exists_variableChange_map_eq` shows that every Weierstrass
curve over `K_v` has an integral model: after an admissible change of variables its coefficients
lie in `𝒪_v`.

This feeds the structure theorem
`WeierstrassCurve.Affine.exists_finiteIndex_addSubgroup_equiv_adicCompletionIntegers` (the group
`E(K_v)` has a finite-index subgroup isomorphic to `(𝒪_v, +)`), which lives in
`EllipticCurves.WeierstrassFormalGroup`.
-/

@[expose] public section

open IsDedekindDomain

namespace WeierstrassCurve.Affine

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  (v : HeightOneSpectrum R)

section IntegralModel

variable (W : Affine (v.adicCompletion K))

/-- Every Weierstrass curve over `K_v` has an integral model: after an admissible change of
variables, the coefficients lie in `𝒪_v`. -/
theorem exists_variableChange_map_eq :
    ∃ (C : VariableChange (v.adicCompletion K))
      (W₀ : WeierstrassCurve (v.adicCompletionIntegers K)),
      W₀.map (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) = C • W :=
  have ⟨C, ⟨W₀, h⟩⟩ := exists_isIntegral (v.adicCompletionIntegers K) W
  ⟨C, W₀, h.symm⟩

end IntegralModel

end WeierstrassCurve.Affine

end

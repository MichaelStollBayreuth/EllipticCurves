/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

public import EllipticCurves.Mathlib.Chabauty.FormalGroupLaw.Invariance
public import EllipticCurves.Mathlib.Chabauty.FormalGroupLaw.Log
public import EllipticCurves.Mathlib.Chabauty.FormalGroupLaw.Points
public import EllipticCurves.Mathlib.Chabauty.FormalGroupLaw.Scaled

/-!
# Formal group laws and their points in the maximal ideal

`ChabautyColeman.FormalGroupLaw O ι` is an `ι`-dimensional commutative formal group law
over `O`: a family of power series `F i` in two blocks of `ι` variables with
`F(X,0) = X`, `F(0,Y) = Y`, `F(X,Y) = F(Y,X)` and `F(F(X,Y),Z) = F(X,F(Y,Z))`, the
substitutions being Mathlib's formal `MvPowerSeries.subst`. (Mathlib's `FormalGroup` is
one-dimensional with points valued in power series rings; here arbitrary finite
dimension and topological `𝔪`-points are needed.)

The development is split across the files re-exported here:
* `EllipticCurves.Mathlib.Chabauty.FormalGroupLaw.Basic` — the structure, the differential
  (Jacobian) matrix at the origin, and base change along a ring homomorphism;
* `EllipticCurves.Mathlib.Chabauty.FormalGroupLaw.Invariance` — closedness of the invariant
  differential (`ChabautyColeman.FormalGroupLaw.pderiv_diffMatrixInv_symm`), the technical heart
  of the logarithm construction;
* `EllipticCurves.Mathlib.Chabauty.FormalGroupLaw.Points` — the commutative monoid of
  `𝔪`-points, each monoid axiom being the corresponding formal axiom of `F` evaluated via
  `ChabautyColeman.MvPSeries.eval_subst`;
* `EllipticCurves.Mathlib.Chabauty.FormalGroupLaw.Log` — the formal logarithm
  `ChabautyColeman.FormalGroupLaw.log` (radial antiderivative of the invariant differential),
  with the bound for the `p`-power denominators of its coefficients;
* `EllipticCurves.Mathlib.Chabauty.FormalGroupLaw.Scaled` — the `c`-scaled formal group law
  `ChabautyColeman.FormalGroupLaw.scaledF` and the additivity of the scaled logarithm for it.

Blueprint nodes: `def:fgl`, `def:fgl-diff`, `def:fgl-log`.
-/

@[expose] public section

end

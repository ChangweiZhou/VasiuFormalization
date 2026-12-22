/-
Compatibility for the Mathlib v4.31.0 upgrade (2026-12-22).

Mathlib v4.28.0 had the scoped notation `W⟮S⟯` for the nonsingular `S`-points of a Weierstrass
curve `W` (`WeierstrassCurve.Affine.Point (WeierstrassCurve.Affine.baseChange W S)`); Mathlib
v4.31.0 removed it. This restores the same notation with the same meaning.
Source: Mathlib v4.28.0, `Mathlib/AlgebraicGeometry/EllipticCurve/Affine/Point.lean`.
-/
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

namespace WeierstrassCurve.Affine

/-- For an algebraic extension `S` of a ring `R`, the type of nonsingular `S`-points on a
Weierstrass curve `W` over `R` in affine coordinates (v4.28.0 notation). -/
scoped notation3:max W' "⟮" S "⟯" => Affine.Point <| baseChange W' S

end WeierstrassCurve.Affine

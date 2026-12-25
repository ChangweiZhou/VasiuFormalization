import Mathlib.AlgebraicGeometry.Geometrically.Connected
import RequestProject.Crystalline.AbelianSchemeCore

/-! # Bridge: Mathlib's geometric connectedness

When this project was pinned, Mathlib had no geometric-connectedness predicate for morphisms of
schemes, so `VasiuICM.HasGeometricallyConnectedFibres` was isolated in
`Crystalline/AbelianSchemeCore.lean`. Mathlib now has `AlgebraicGeometry.GeometricallyConnected`
(connected fibres over every field-valued point). It implies the project's predicate, which asks
this only over algebraically closed fields.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace VasiuICM.MathlibBridge

/-- Mathlib's `GeometricallyConnected` gives the project's `HasGeometricallyConnectedFibres`. -/
theorem hasGeometricallyConnectedFibres_of_geometricallyConnected {X S : Scheme.{u}}
    (f : X ⟶ S) [GeometricallyConnected f] : HasGeometricallyConnectedFibres f := by
  intro K _ _ s
  exact GeometricallyConnected.geometrically_connectedSpace s (pullback.fst f s)
    (pullback.snd f s) (IsPullback.of_hasPullback f s)

end VasiuICM.MathlibBridge

#print axioms VasiuICM.MathlibBridge.hasGeometricallyConnectedFibres_of_geometricallyConnected

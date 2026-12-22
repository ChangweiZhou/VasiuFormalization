import Mathlib.AlgebraicGeometry.Geometrically.Basic
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.Topology.Connected.Basic

/-! Native geometric connectedness descends along a genuinely surjective
source map. Each geometric target fibre is the continuous surjective image
of the actual source fibre, obtained by pasting actual pullback squares. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits
namespace VasiuICM

theorem nativeGeometricallyConnected_of_surjective_comp
    {X Y S : Scheme.{u}} (q : X ⟶ Y) (p : Y ⟶ S) [Surjective q]
    (h : geometrically (fun T : Scheme.{u} => ConnectedSpace T) (q ≫ p)) :
    geometrically (fun T : Scheme.{u} => ConnectedSpace T) p := by
  intro K _ y Z fst snd H
  letI : ConnectedSpace (pullback q fst : Scheme.{u}) :=
    h y (pullback.fst q fst) (pullback.snd q fst ≫ snd)
      ((IsPullback.of_hasPullback q fst).paste_vert H)
  exact (pullback.snd q fst).surjective.connectedSpace (pullback.snd q fst).continuous

#print axioms nativeGeometricallyConnected_of_surjective_comp
end VasiuICM

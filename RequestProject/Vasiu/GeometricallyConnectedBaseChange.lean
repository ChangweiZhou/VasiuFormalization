import RequestProject.Crystalline.AbelianSchemeCore
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting

/-! # Geometric connectedness under actual base change

An algebraically closed field fibre of a base-changed morphism is canonically
isomorphic to the original morphism's fibre at the composite field point.
Thus the original geometric-connectedness hypothesis gives the same property
after arbitrary scheme base change.
-/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace VasiuICM.HasGeometricallyConnectedFibres

/-- Geometric connectedness is preserved by an arbitrary base change, using
the canonical isomorphism of the actual iterated pullbacks. -/
theorem pullback_snd
    {X S T : Scheme.{u}} {f : X ⟶ S}
    (hf : HasGeometricallyConnectedFibres f) (g : T ⟶ S) :
    HasGeometricallyConnectedFibres (pullback.snd f g) := by
  intro K _ _ t
  letI : ConnectedSpace ((pullback f (t ≫ g) : Scheme.{u}) : Type u) :=
    hf K (t ≫ g)
  let e := pullbackLeftPullbackSndIso f g t
  exact e.inv.surjective.connectedSpace e.inv.continuous

end VasiuICM.HasGeometricallyConnectedFibres

#print axioms VasiuICM.HasGeometricallyConnectedFibres.pullback_snd

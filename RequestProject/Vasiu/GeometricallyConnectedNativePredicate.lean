import RequestProject.Vasiu.GeometricallyConnectedCarrierComparison
import Mathlib.AlgebraicGeometry.Geometrically.Basic

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM

/-- The stored algebraically-closed-field predicate is equivalent to native
geometrically ConnectedSpace, including all field extensions and all genuine
Cartesian fibre realizations. -/
theorem hasGeometricallyConnectedFibres_iff_native
    {X S : Scheme.{u}} (f : X ⟶ S) :
    HasGeometricallyConnectedFibres f ↔
      geometrically (fun Y : Scheme.{u} => ConnectedSpace Y) f := by
  constructor
  · intro hf K _ t Z a b H
    letI : ConnectedSpace ((pullback f t : Scheme.{u}) : Type u) :=
      hf.connectedSpace_pullback_field K t
    exact H.isoPullback.inv.surjective.connectedSpace H.isoPullback.inv.continuous
  · intro hf K _ _ t
    exact hf t (pullback.fst f t) (pullback.snd f t) (IsPullback.of_hasPullback f t)

end VasiuICM
#print axioms VasiuICM.hasGeometricallyConnectedFibres_iff_native

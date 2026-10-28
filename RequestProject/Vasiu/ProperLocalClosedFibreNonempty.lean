import RequestProject.Vasiu.ProperOriginalGeometricGoodFibre
import RequestProject.Vasiu.ProperSurjectiveLocalClopenDescent

/-! Properness supplies nonemptiness of the actual closed fibre from any
point of the original family. This closes the distinction between
preconnectedness and connectedness without assuming surjectivity. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace VasiuICM

theorem proper_local_closedFibre_nonempty_of_nonempty
    {B : Type u} [CommRing B] [IsLocalRing B] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of B)) [IsProper p] (hX : Nonempty X) :
    Nonempty (p.fiber (IsLocalRing.closedPoint B)) := by
  obtain ⟨x⟩ := hX
  have hc : IsClosed (p '' Set.univ) := p.isClosedMap Set.univ isClosed_univ
  have hm : IsLocalRing.closedPoint B ∈ p '' Set.univ :=
    (IsLocalRing.specializes_closedPoint (p x)).mem_closed hc ⟨x, trivial, rfl⟩
  obtain ⟨y, _, hy⟩ := hm
  have hr : y ∈ Set.range (p.fiberι (IsLocalRing.closedPoint B)) := by
    rw [p.range_fiberι]
    exact hy
  obtain ⟨z, _⟩ := hr
  exact ⟨z⟩

theorem proper_local_closedFibre_nonempty_of_nonempty_fibre
    {B : Type u} [CommRing B] [IsLocalRing B] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of B)) [IsProper p] (s : Spec (.of B))
    (hs : Nonempty (p.fiber s)) : Nonempty (p.fiber (IsLocalRing.closedPoint B)) := by
  obtain ⟨x⟩ := hs
  exact proper_local_closedFibre_nonempty_of_nonempty p ⟨p.fiberι s x⟩

theorem proper_original_closedFibre_connected_of_geometric_good_fibre
    {B : Type u} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of B))
    [IsProper p] [Flat p] [LocallyOfFinitePresentation p]
    (s : Spec (.of B))
    (hs : HasGeometricallyConnectedFibres (p.fiberToSpecResidueField s)) :
    ConnectedSpace (p.fiber (IsLocalRing.closedPoint B)) := by
  letI : ConnectedSpace (p.fiber s) := hs.connectedSpace_of_field
  letI : PreconnectedSpace (p.fiber (IsLocalRing.closedPoint B)) :=
    proper_original_closedFibre_preconnected_of_geometric_good_fibre p s hs
  exact ⟨proper_local_closedFibre_nonempty_of_nonempty_fibre p s inferInstance⟩

end VasiuICM
#print axioms VasiuICM.proper_local_closedFibre_nonempty_of_nonempty
#print axioms VasiuICM.proper_local_closedFibre_nonempty_of_nonempty_fibre
#print axioms VasiuICM.proper_original_closedFibre_connected_of_geometric_good_fibre

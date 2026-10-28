import RequestProject.Vasiu.ProperOriginalClosedFibrePreconnected
import RequestProject.Vasiu.LocalCompletionGoodFibre

/-! An actual original-fibre theorem: for a proper flat locally finitely
presented scheme over a noetherian local ring, one geometrically connected
original fibre forces the original closed fibre to be preconnected. All
completion/effectivity inputs are produced, not supplied as hypotheses. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM

theorem proper_original_closedFibre_preconnected_of_geometric_good_fibre
    {B : Type u} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of B))
    [IsProper p] [Flat p] [LocallyOfFinitePresentation p]
    (s : Spec (.of B))
    (hs : HasGeometricallyConnectedFibres (p.fiberToSpecResidueField s)) :
    PreconnectedSpace (p.fiber (IsLocalRing.closedPoint B)) := by
  obtain ⟨t,ht,hconn⟩ := localCompletionPoint_exists_connected_fibre_above p s hs
  letI := hconn
  exact proper_original_closedFibre_preconnected_of_localCompletion_fibre p t inferInstance
end VasiuICM
#print axioms VasiuICM.proper_original_closedFibre_preconnected_of_geometric_good_fibre

import RequestProject.Vasiu.ProperLocalFiniteResidueExtensionConnected
import RequestProject.Vasiu.GeometricConnectednessFiniteFieldCriterionNonempty
import RequestProject.Vasiu.NativeResidueGeometricTransfer

/-! Genuine geometric specialization over a noetherian local ring: a proper
flat locally finitely presented original family with one geometrically
connected fibre has geometrically connected closed fibre. Finite-field tests,
proper effectivity, residue stages, and nonemptiness are all produced. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM

theorem proper_local_literal_closedFibre_geometricallyConnected_of_good_fibre
    {B : Type u} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of B))
    [IsProper p] [Flat p] [LocallyOfFinitePresentation p]
    (s : Spec (.of B))
    (hs : HasGeometricallyConnectedFibres (p.fiberToSpecResidueField s)) :
    HasGeometricallyConnectedFibres
      (pullback.snd p (Spec.map (CommRingCat.ofHom (IsLocalRing.residue B)))) := by
  let k := IsLocalRing.ResidueField B
  let a := Spec.map (CommRingCat.ofHom (IsLocalRing.residue B))
  let q := pullback.snd p a
  letI : ConnectedSpace ↥(pullback p a : Scheme.{u}) :=
    proper_local_finite_residueExtension_connected_of_geometric_good_fibre p s hs k
  apply geometricallyConnectedFibres_of_finite_field_tests_of_nonempty q
  intro L hL hkL hfin
  letI : Algebra B L := ((algebraMap k L).comp (IsLocalRing.residue B)).toAlgebra
  letI : IsScalarTower B k L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let b := Spec.map (CommRingCat.ofHom (algebraMap k L))
  let c := Spec.map (CommRingCat.ofHom (algebraMap B L))
  have hc : b ≫ a = c := by
    rw [← Spec.map_comp]
    rfl
  let e := iteratedPullbackComparison p a b c hc
  letI : ConnectedSpace ↥(pullback p c : Scheme.{u}) :=
    proper_local_finite_residueExtension_connected_of_geometric_good_fibre p s hs L
  exact e.inv.surjective.connectedSpace e.inv.continuous

theorem proper_local_closedFibre_geometricallyConnected_of_good_fibre
    {B : Type u} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of B))
    [IsProper p] [Flat p] [LocallyOfFinitePresentation p]
    (s : Spec (.of B))
    (hs : HasGeometricallyConnectedFibres (p.fiberToSpecResidueField s)) :
    HasGeometricallyConnectedFibres
      (p.fiberToSpecResidueField (IsLocalRing.closedPoint B)) :=
  native_closedFibre_geometricallyConnected_of_literal_residue p
    (proper_local_literal_closedFibre_geometricallyConnected_of_good_fibre p s hs)

end VasiuICM
#print axioms VasiuICM.proper_local_literal_closedFibre_geometricallyConnected_of_good_fibre
#print axioms VasiuICM.proper_local_closedFibre_geometricallyConnected_of_good_fibre

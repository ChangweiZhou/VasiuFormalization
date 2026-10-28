import Mathlib.AlgebraicGeometry.Fiber
import RequestProject.Vasiu.NativeClosedPointResidueIso
import RequestProject.Vasiu.GeometricallyConnectedSurjectiveDescent
import RequestProject.Vasiu.PointedIteratedPullbackComparison

/-! Transfer from the literal local-ring residue fibre to the native scheme
closed fibre by the canonical residue-field iso and actual pullback readbacks.
No finiteness or scalar transport across an arbitrary field iso is required. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM

theorem native_closedFibre_geometricallyConnected_of_literal_residue
    {B : Type u} [CommRing B] [IsLocalRing B] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of B))
    (h : HasGeometricallyConnectedFibres
      (pullback.snd p (Spec.map (CommRingCat.ofHom (IsLocalRing.residue B))))) :
    HasGeometricallyConnectedFibres
      (p.fiberToSpecResidueField (IsLocalRing.closedPoint B)) := by
  let a := (Spec (.of B)).fromSpecResidueField (IsLocalRing.closedPoint B)
  let b := Spec.map (CommRingCat.ofHom (IsLocalRing.residue B))
  let r := Spec.map (nativeClosedPointResidueIso B).hom
  have hr : r ≫ a = b := nativeClosedPointResidueIso_spec B
  let e := iteratedPullbackComparison p a r b hr
  have he : e.inv ≫ pullback.snd (pullback.snd p a) r = pullback.snd p b := by
    rw [← iteratedPullbackComparison_hom_snd p a r b hr]
    exact e.inv_hom_id_assoc _
  have hbase : HasGeometricallyConnectedFibres (pullback.snd (pullback.snd p a) r) :=
    h.of_carrier_iso e he
  letI : IsIso r := by dsimp only [r]; infer_instance
  exact HasGeometricallyConnectedFibres.of_surjective_baseChange
    (pullback.snd p a) r hbase
end VasiuICM
#print axioms VasiuICM.native_closedFibre_geometricallyConnected_of_literal_residue

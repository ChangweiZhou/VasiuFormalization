import RequestProject.Vasiu.LocalCompletionPointFaithfullyFlat
import RequestProject.Vasiu.LocalCompletionPointPowerZero
import RequestProject.Vasiu.GeometricallyConnectedImageFibre

/-! Faithful flatness supplies actual points above every original prime.
Connectedness of their fibres is obtained from GEOMETRIC connectedness of the
original fibre, never from ordinary connectedness alone. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM

theorem localCompletionPointSpecMap_structure (B : Type u) [CommRing B] [IsLocalRing B] :
    localCompletionPointSpecMap B ≫
      coefficientCompletedBaseStructure (IsLocalRing.maximalIdeal B) =
        Spec.map (CommRingCat.ofHom (algebraMap B (LocalCompletionPointRing B))) := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  apply congrArg (fun f : B →+* LocalCompletionPointRing B => Spec.map (CommRingCat.ofHom f))
  exact (IsScalarTower.algebraMap_eq B (LocalMaximalCompletion B)
    (LocalCompletionPointRing B)).symm

theorem localCompletionPointSpecMap_surjective
    (B : Type u) [CommRing B] [IsLocalRing B] [IsNoetherianRing B] :
    Function.Surjective (localCompletionPointSpecMap B ≫
      coefficientCompletedBaseStructure (IsLocalRing.maximalIdeal B)) := by
  rw [localCompletionPointSpecMap_structure]
  letI := localCompletionPointRing_faithfullyFlat B
  exact PrimeSpectrum.comap_surjective_of_faithfullyFlat

theorem connected_baseChange_fibre_of_geometricallyConnected_image
    {X S T : Scheme.{u}} (p : X ⟶ S) (g : T ⟶ S) (t : T)
    (h : HasGeometricallyConnectedFibres (p.fiberToSpecResidueField (g t))) :
    ConnectedSpace ((pullback.snd p g).fiber t) := by
  let a := S.fromSpecResidueField (g t)
  let b := T.fromSpecResidueField t
  let r := Spec.map (g.residueFieldMap t)
  have hr : r ≫ a = b ≫ g := g.SpecMap_residueFieldMap_fromSpecResidueField t
  let eL := iteratedPullbackComparison p a r (b ≫ g) hr
  let eR := pullbackLeftPullbackSndIso p g b
  let e := eL ≪≫ eR.symm
  letI : ConnectedSpace ((pullback (pullback.snd p a) r : Scheme.{u}) : Type u) := by
    change ConnectedSpace ((pullback (p.fiberToSpecResidueField (g t)) r : Scheme.{u}) : Type u)
    exact h.connectedSpace_pullback_field _ r
  exact e.hom.surjective.connectedSpace e.hom.continuous

theorem localCompletionPoint_exists_connected_fibre_above
    {B : Type u} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of B)) (s : Spec (.of B))
    (hs : HasGeometricallyConnectedFibres (p.fiberToSpecResidueField s)) :
    ∃ t : Spec (.of (LocalCompletionPointRing B)),
      (localCompletionPointSpecMap B ≫
        coefficientCompletedBaseStructure (IsLocalRing.maximalIdeal B)) t = s ∧
      ConnectedSpace ((pullback.snd p (localCompletionPointSpecMap B ≫
        coefficientCompletedBaseStructure (IsLocalRing.maximalIdeal B))).fiber t) := by
  let g := localCompletionPointSpecMap B ≫
    coefficientCompletedBaseStructure (IsLocalRing.maximalIdeal B)
  obtain ⟨t,ht⟩ := localCompletionPointSpecMap_surjective B s
  change g t = s at ht
  refine ⟨t,ht,?_⟩
  apply connected_baseChange_fibre_of_geometricallyConnected_image p g t
  exact Eq.mp (congrArg
    (fun x : Spec (.of B) => HasGeometricallyConnectedFibres
      (p.fiberToSpecResidueField x)) ht.symm) hs
end VasiuICM
#print axioms VasiuICM.localCompletionPointSpecMap_structure
#print axioms VasiuICM.localCompletionPointSpecMap_surjective
#print axioms VasiuICM.connected_baseChange_fibre_of_geometricallyConnected_image
#print axioms VasiuICM.localCompletionPoint_exists_connected_fibre_above

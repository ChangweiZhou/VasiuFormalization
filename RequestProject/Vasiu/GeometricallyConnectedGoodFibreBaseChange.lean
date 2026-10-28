import RequestProject.Vasiu.LocalCompletionGoodFibre

/-! Literal geometric-good fibres persist under arbitrary base change.
Surjectivity is used only to find a point above a prescribed original point;
ordinary connectedness is never substituted for geometric connectedness. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM

theorem geometricallyConnected_baseChange_fibre_of_image
    {X S T : Scheme.{u}} (p : X ⟶ S) (g : T ⟶ S) (t : T)
    (h : HasGeometricallyConnectedFibres (p.fiberToSpecResidueField (g t))) :
    HasGeometricallyConnectedFibres ((pullback.snd p g).fiberToSpecResidueField t) := by
  let a := S.fromSpecResidueField (g t)
  let b := T.fromSpecResidueField t
  let r := Spec.map (g.residueFieldMap t)
  have hr : r ≫ a = b ≫ g := g.SpecMap_residueFieldMap_fromSpecResidueField t
  let eL := iteratedPullbackComparison p a r (b ≫ g) hr
  let eR := pullbackLeftPullbackSndIso p g b
  let e := eL ≪≫ eR.symm
  have hL : eL.inv ≫ pullback.snd (pullback.snd p a) r = pullback.snd p (b ≫ g) := by
    rw [← iteratedPullbackComparison_hom_snd p a r (b ≫ g) hr]
    exact eL.inv_hom_id_assoc _
  have he : e.inv ≫ pullback.snd (pullback.snd p a) r =
      pullback.snd (pullback.snd p g) b := by
    change (eR.hom ≫ eL.inv) ≫ _ = _
    rw [Category.assoc, hL]
    exact pullbackLeftPullbackSndIso_hom_snd p g b
  have he' : e.hom ≫ pullback.snd (pullback.snd p g) b =
      pullback.snd (pullback.snd p a) r := by
    rw [← he]
    exact e.hom_inv_id_assoc _
  exact (h.pullback_snd r).of_carrier_iso e.symm he'

theorem exists_geometricallyConnected_fibre_above_of_surjective
    {X S T : Scheme.{u}} (p : X ⟶ S) (g : T ⟶ S)
    (hg : Function.Surjective g) (s : S)
    (hs : HasGeometricallyConnectedFibres (p.fiberToSpecResidueField s)) :
    ∃ t : T, g t = s ∧
      HasGeometricallyConnectedFibres ((pullback.snd p g).fiberToSpecResidueField t) := by
  obtain ⟨t, ht⟩ := hg s
  refine ⟨t, ht, geometricallyConnected_baseChange_fibre_of_image p g t ?_⟩
  exact Eq.mp (congrArg (fun x : S =>
    HasGeometricallyConnectedFibres (p.fiberToSpecResidueField x)) ht.symm) hs

theorem faithfullyFlat_exists_geometricallyConnected_fibre_above
    {B C : Type u} [CommRing B] [CommRing C] [Algebra B C]
    [Module.FaithfullyFlat B C] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of B)) (s : Spec (.of B))
    (hs : HasGeometricallyConnectedFibres (p.fiberToSpecResidueField s)) :
    ∃ t : Spec (.of C),
      (Spec.map (CommRingCat.ofHom (algebraMap B C))) t = s ∧
      HasGeometricallyConnectedFibres
        ((pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap B C)))).fiberToSpecResidueField t) :=
  exists_geometricallyConnected_fibre_above_of_surjective p _
    PrimeSpectrum.comap_surjective_of_faithfullyFlat s hs

end VasiuICM
#print axioms VasiuICM.geometricallyConnected_baseChange_fibre_of_image
#print axioms VasiuICM.exists_geometricallyConnected_fibre_above_of_surjective
#print axioms VasiuICM.faithfullyFlat_exists_geometricallyConnected_fibre_above

import RequestProject.Vasiu.GeometricallyConnectedSurjectiveDescent
import RequestProject.Vasiu.PointedIteratedPullbackComparison
import Mathlib.AlgebraicGeometry.Fiber

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM

/-- A single geometric-good base-change fibre descends to its original image
fibre. Only the residue-field Spec map is surjective; the whole base-change
map is arbitrary. -/
theorem geometricallyConnected_fibre_image_of_baseChange_fibre
    {X S T : Scheme.{u}} (f : X ⟶ S) (g : T ⟶ S)
    (y : T)
    (hf : HasGeometricallyConnectedFibres ((pullback.snd f g).fiberToSpecResidueField y)) :
    HasGeometricallyConnectedFibres (f.fiberToSpecResidueField (g y)) := by
  let a := S.fromSpecResidueField (g y)
  let b := T.fromSpecResidueField y
  let r := Spec.map (g.residueFieldMap y)
  have hr : r ≫ a = b ≫ g := g.SpecMap_residueFieldMap_fromSpecResidueField y
  let eL := iteratedPullbackComparison f a r (b ≫ g) hr
  let eR := pullbackLeftPullbackSndIso f g b
  let e := eL ≪≫ eR.symm
  have hL : eL.inv ≫ pullback.snd (pullback.snd f a) r = pullback.snd f (b ≫ g) := by
    rw [← iteratedPullbackComparison_hom_snd f a r (b ≫ g) hr]
    exact eL.inv_hom_id_assoc _
  have he : e.inv ≫ pullback.snd (pullback.snd f a) r =
      pullback.snd (pullback.snd f g) b := by
    change (eR.hom ≫ eL.inv) ≫ _ = _
    rw [Category.assoc,hL]
    exact pullbackLeftPullbackSndIso_hom_snd f g b
  have hbase : HasGeometricallyConnectedFibres (pullback.snd (pullback.snd f a) r) :=
    hf.of_carrier_iso e he
  letI : Surjective r := ⟨Function.surjective_to_subsingleton r⟩
  exact HasGeometricallyConnectedFibres.of_surjective_baseChange (pullback.snd f a) r hbase

end VasiuICM
#print axioms VasiuICM.geometricallyConnected_fibre_image_of_baseChange_fibre

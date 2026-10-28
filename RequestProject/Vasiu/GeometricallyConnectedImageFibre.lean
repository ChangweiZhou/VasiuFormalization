import RequestProject.Vasiu.GeometricallyConnectedSurjectiveDescent
import RequestProject.Vasiu.PointedIteratedPullbackComparison
import Mathlib.AlgebraicGeometry.Fiber

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.HasGeometricallyConnectedFibres

/-- The actual fibre at an image point is geometrically connected. Only the
residue-field Spec map is used as surjective, not the whole base map. -/
theorem fibre_at_image
    {X S T : Scheme.{u}} (f : X ⟶ S) (g : T ⟶ S)
    (hf : HasGeometricallyConnectedFibres (pullback.snd f g)) (y : T) :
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
    (hf.pullback_snd b).of_carrier_iso e he
  letI : Surjective r := ⟨Function.surjective_to_subsingleton r⟩
  exact of_surjective_baseChange (pullback.snd f a) r hbase

end VasiuICM.HasGeometricallyConnectedFibres
#print axioms VasiuICM.HasGeometricallyConnectedFibres.fibre_at_image

import RequestProject.Vasiu.GeometricallyConnectedSurjectiveDescent
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent

/-! Geometric fibre connectedness of the same model from its literal faithful
scalar extension. This is not ordinary connectedness of the total space. -/
set_option autoImplicit false
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {D R : Type u} [CommRing D] [CommRing R] [Algebra D R]
  [Module.FaithfullyFlat D R]
  {X : Scheme.{u}} (f : X ⟶ Spec (.of D))
  (A : AbelianSchemeCore (Spec (.of R)))
  (e : pullback f (Spec.map (CommRingCat.ofHom (algebraMap D R))) ≅ A.carrier)
  (he : e.inv ≫ pullback.snd _ _ = A.hom)

include A e he
theorem geometricallyConnected_of_faithful_affine_abelian_baseChange :
    HasGeometricallyConnectedFibres f := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap D R))
  have hp : Flat g ∧ Surjective g :=
    (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap D R))).mpr
      (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  letI : Surjective g := hp.2
  exact HasGeometricallyConnectedFibres.of_surjective_baseChange f g
    (A.connected_fibres.of_carrier_iso e he)
end VasiuICM
#print axioms VasiuICM.geometricallyConnected_of_faithful_affine_abelian_baseChange

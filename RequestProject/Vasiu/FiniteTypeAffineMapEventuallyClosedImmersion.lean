import RequestProject.Vasiu.FiniteTypeMapEventuallySurjective
import RequestProject.Vasiu.AwayMapSurjectiveOfClosedRestriction

/-! Eventual closed immersion for the SAME affine coefficient-model map.
Only its source scheme's finite type over the base is needed. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM
variable {D R B C : Type u} [CommRing D] [CommRing R]
  [CommRing B] [CommRing C] [Algebra D R] [Algebra D B] [Algebra D C]

theorem finite_type_affineMap_eventually_closedImmersion
    [Algebra.FiniteType D C] (f : B →ₐ[D] C)
    (E0 : Subalgebra D R) (hE0 : E0.FG)
    [IsClosedImmersion (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.map (AlgHom.id R R) f).toRingHom))] :
    ∃ E : Subalgebra D R, E0 ≤ E ∧ E.FG ∧
      IsClosedImmersion (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.map (AlgHom.id E E) f).toRingHom)) := by
  have hs := ringHom_surjective_of_spec_closedImmersion
    (Algebra.TensorProduct.map (AlgHom.id R R) f).toRingHom
  obtain ⟨E,hE0E,hE,he⟩ := finite_type_map_eventually_surjective f E0 hE0 hs
  exact ⟨E,hE0E,hE,IsClosedImmersion.spec_of_surjective _ he⟩

end VasiuICM
#print axioms VasiuICM.finite_type_affineMap_eventually_closedImmersion

import RequestProject.Vasiu.CoefficientStageScalarMapPushout
import RequestProject.Vasiu.TensorCoefficientPushoutSquare
import RequestProject.Vasiu.NestedCoefficientStageFlattening

/-! Canonical identification of the actual right tensor stage with its
flattened coefficient model. It is constructed from the two actual pushouts
and characterized on BOTH canonical generators. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits TensorProduct
namespace VasiuICM
variable {R0 R : Type u} [CommRing R0] [CommRing R] [Algebra R0 R]
variable (E : Subalgebra R0 R) (T : Subalgebra E R)
variable (B : Type u) [CommRing B] [Algebra R0 B]

/-- The two objects represent the same literal scalar pushout. -/
def coefficientStageRightFlattenIso :
    CommRingCat.of ((E ⊗[R0] B) ⊗[E] T) ≅
      CommRingCat.of ((flattenCoefficientStage E T) ⊗[R0] B) :=
  (CommRingCat.isPushout_tensorProduct E (E ⊗[R0] B) T).isoIsPushout _ _
    (coefficientStage_scalar_isPushout (B := B) (le_flattenCoefficientStage E T))

theorem coefficientStageRightFlattenIso_left :
    tensorCoefficientLeft E T (E ⊗[R0] B) ≫
      (coefficientStageRightFlattenIso E T B).hom =
      CommRingCat.ofHom (coefficientStageMap (B := B) (le_flattenCoefficientStage E T)).toRingHom := by
  exact (CommRingCat.isPushout_tensorProduct E (E ⊗[R0] B) T).inl_isoIsPushout_hom _ _
    (coefficientStage_scalar_isPushout (B := B) (le_flattenCoefficientStage E T))

theorem coefficientStageRightFlattenIso_right :
    CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : T →ₐ[E] (E ⊗[R0] B) ⊗[E] T).toRingHom ≫
      (coefficientStageRightFlattenIso E T B).hom =
      CommRingCat.ofHom (algebraMap (flattenCoefficientStage E T)
        ((flattenCoefficientStage E T) ⊗[R0] B)) := by
  exact (CommRingCat.isPushout_tensorProduct E (E ⊗[R0] B) T).inr_isoIsPushout_hom _ _
    (coefficientStage_scalar_isPushout (B := B) (le_flattenCoefficientStage E T))

end VasiuICM
#print axioms VasiuICM.coefficientStageRightFlattenIso
#print axioms VasiuICM.coefficientStageRightFlattenIso_left
#print axioms VasiuICM.coefficientStageRightFlattenIso_right

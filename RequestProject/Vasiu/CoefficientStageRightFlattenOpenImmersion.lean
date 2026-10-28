import RequestProject.Vasiu.CoefficientStageRightFlattenNaturality
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion

/-! Transfer of open immersion through the CONSTRUCTED canonical flattening
and its checked same-map naturality square. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM
variable {R0 R : Type u} [CommRing R0] [CommRing R] [Algebra R0 R]
variable (E : Subalgebra R0 R) (T : Subalgebra E R)
variable {B C : Type u} [CommRing B] [Algebra R0 B] [CommRing C] [Algebra R0 C]

theorem coefficientStageRightFlatten_isOpenImmersion
    (f : E ⊗[R0] B →ₐ[E] E ⊗[R0] C)
    [IsOpenImmersion (Spec.map (tensorCoefficientRingMap E T f))] :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (coefficientStageScalarMapExtension (le_flattenCoefficientStage E T) f).toRingHom)) := by
  let g := CommRingCat.ofHom
    (coefficientStageScalarMapExtension (le_flattenCoefficientStage E T) f).toRingHom
  have h : Spec.map g ≫ Spec.map (coefficientStageRightFlattenIso E T B).hom =
      Spec.map (coefficientStageRightFlattenIso E T C).hom ≫
        Spec.map (tensorCoefficientRingMap E T f) := by
    have hh := congrArg (fun k => Spec.map k) (coefficientStageRightFlattenIso_naturality E T f)
    simp only [Spec.map_comp] at hh
    exact hh.symm
  apply (CategoryTheory.MorphismProperty.cancel_right_of_respectsIso
    (P := @IsOpenImmersion) (Spec.map g)
      (Spec.map (coefficientStageRightFlattenIso E T B).hom)).mp
  rw [h]
  infer_instance

end VasiuICM
#print axioms VasiuICM.coefficientStageRightFlatten_isOpenImmersion

import RequestProject.Vasiu.NativeCommutativeTranslationOperations

/-! Binary multiplication and inversion intertwine actual native translations
as scheme-object morphisms, before any quotient operation exists. -/
noncomputable section
universe u v
open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
namespace VasiuICM
variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
variable [BraidedCategory C] {G : C} [GrpObj G] [IsCommMonObj G]

theorem native_mulRight_tensor_mul (a b : 𝟙_ C ⟶ G) :
    ((GrpObj.mulRight a).hom ⊗ₘ (GrpObj.mulRight b).hom) ≫ μ[G] =
      μ[G] ≫ (GrpObj.mulRight (a*b)).hom := by
  rw [MonObj.mul_eq_mul,MonObj.comp_mul,tensorHom_fst,tensorHom_snd]
  exact native_mulRight_pair_mul (fst G G) (snd G G) a b

theorem native_mulRight_comp_inverse (a : 𝟙_ C ⟶ G) :
    (GrpObj.mulRight a).hom ≫ ι[G] =
      ι[G] ≫ (GrpObj.mulRight a⁻¹).hom := by
  simpa only [Category.id_comp,CategoryTheory.Hom.inv_def] using!
    (native_mulRight_inverse (𝟙 G) a)

end VasiuICM
#print axioms VasiuICM.native_mulRight_tensor_mul
#print axioms VasiuICM.native_mulRight_comp_inverse

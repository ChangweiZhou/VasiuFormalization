import RequestProject.Vasiu.NativeCommutativeTranslationOperations
import RequestProject.Vasiu.NativeGroupSectionTranslation

/-! A native group homomorphism is invariant under translation by an actual
section in its kernel. This is a morphism identity on all tests. -/
noncomputable section
universe u v
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM
variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
variable {G H : C} [GrpObj G] [GrpObj H]

theorem native_mulRight_comp_of_killed (f : G ⟶ H) [IsMonHom f]
    (a : 𝟙_ C ⟶ G) (ha : a ≫ f = 1) :
    (GrpObj.mulRight a).hom ≫ f = f := by
  have ht := native_comp_mulRight (𝟙 G) a
  rw [Category.id_comp] at ht
  rw [ht,MonObj.mul_comp,Category.id_comp,Category.assoc,ha,MonObj.comp_one,mul_one]

namespace CommGroupSchemeOver
variable {S : Scheme.{u}} (G H : CommGroupSchemeOver S)
theorem sectionTranslation_comp_of_killed (f : G.overObj ⟶ H.overObj) [IsMonHom f]
    (P : SchemeHomOver (𝟙 S) G.hom)
    (hP : schemeHomOverToOverHom P ≫ f = 1) :
    (G.sectionTranslationIso P).hom ≫ f.left = f.left := by
  exact congrArg (fun a : G.overObj ⟶ H.overObj => a.left)
    (native_mulRight_comp_of_killed f (schemeHomOverToOverHom P) hP)
end CommGroupSchemeOver
end VasiuICM
#print axioms VasiuICM.native_mulRight_comp_of_killed
#print axioms VasiuICM.CommGroupSchemeOver.sectionTranslation_comp_of_killed

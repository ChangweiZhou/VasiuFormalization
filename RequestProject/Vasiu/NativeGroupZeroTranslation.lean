import RequestProject.Vasiu.NativeCommutativeTranslationOperations
import RequestProject.Crystalline.GroupSchemeOver

/-! Literal translation of the original zero is the translating section. -/
noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
namespace VasiuICM
universe u v
variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
variable {X : C} [GrpObj X]

theorem native_one_mulRight (a : 𝟙_ C ⟶ X) :
    η[X] ≫ (GrpObj.mulRight a).hom = a := by
  have hu : toUnit (𝟙_ C) = 𝟙 (𝟙_ C) := Subsingleton.elim _ _
  have ho : (1 : 𝟙_ C ⟶ X) = η[X] := by
    rw [CategoryTheory.Hom.one_def,hu,Category.id_comp]
  have h := native_comp_mulRight (1 : 𝟙_ C ⟶ X) a
  rw [← ho]
  simpa only [hu,Category.id_comp,one_mul] using! h

namespace CommGroupSchemeOver
variable {S : Scheme} (G : CommGroupSchemeOver S)
theorem one_nativeTranslation (a : 𝟙_ (Over S) ⟶ G.overObj) :
    G.one ≫ (GrpObj.mulRight a).hom.left = a.left :=
  congrArg (fun f : 𝟙_ (Over S) ⟶ G.overObj => f.left) (native_one_mulRight a)
end CommGroupSchemeOver
end VasiuICM
#print axioms VasiuICM.native_one_mulRight
#print axioms VasiuICM.CommGroupSchemeOver.one_nativeTranslation

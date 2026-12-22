import RequestProject.Vasiu.NativeGroupSectionTranslation

/-! Cancellation for the same native translations on arbitrary scheme tests.
This is stronger than cancellation of geometric points and is suitable for
proving actual translation graphs disjoint. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u v
open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
namespace VasiuICM

theorem native_mulRight_cancel_section
    {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    {G X : C} [GrpObj G] (a b : 𝟙_ C ⟶ G) (f : X ⟶ G)
    (h : f ≫ (GrpObj.mulRight a).hom = f ≫ (GrpObj.mulRight b).hom) :
    toUnit X ≫ a = toUnit X ≫ b := by
  have ht : f ≫ toUnit G = toUnit X := Subsingleton.elim _ _
  have hh : f * (toUnit X ≫ a) = f * (toUnit X ≫ b) := by
    simpa only [GrpObj.mulRight, ← CategoryTheory.Hom.mul_def,
      MonObj.comp_mul, Category.comp_id, ← Category.assoc, ht] using h
  exact mul_left_cancel hh

#print axioms native_mulRight_cancel_section
end VasiuICM

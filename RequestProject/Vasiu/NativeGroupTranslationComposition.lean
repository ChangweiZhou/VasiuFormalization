import RequestProject.Vasiu.NativeGroupSectionTranslation

/-! Composition of the same native right translations. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u v
open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
namespace VasiuICM
variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
variable {G : C} [GrpObj G]

theorem native_mulRight_hom_mul (a b : 𝟙_ C ⟶ G) :
    (GrpObj.mulRight a).hom ≫ (GrpObj.mulRight b).hom =
      (GrpObj.mulRight (a*b)).hom := by
  have ht : (GrpObj.mulRight a).hom ≫ toUnit G = toUnit G := Subsingleton.elim _ _
  change (GrpObj.mulRight a).hom ≫ ((𝟙 G) * (toUnit G ≫ b)) =
    (𝟙 G) * (toUnit G ≫ (a*b))
  rw [MonObj.comp_mul, Category.comp_id, ← Category.assoc, ht, MonObj.comp_mul]
  change ((𝟙 G) * (toUnit G ≫ a)) * (toUnit G ≫ b) =
    (𝟙 G) * ((toUnit G ≫ a) * (toUnit G ≫ b))
  exact mul_assoc _ _ _

theorem native_mulRight_hom_one :
    (GrpObj.mulRight (1 : 𝟙_ C ⟶ G)).hom = 𝟙 G := by
  have hu : toUnit (𝟙_ C) = 𝟙 (𝟙_ C) := Subsingleton.elim _ _
  have ho : (1 : 𝟙_ C ⟶ G) = η[G] := by
    rw [CategoryTheory.Hom.one_def, hu, Category.id_comp]
  rw [ho, GrpObj.mulRight_one]
  rfl

#print axioms native_mulRight_hom_mul
#print axioms native_mulRight_hom_one
end VasiuICM

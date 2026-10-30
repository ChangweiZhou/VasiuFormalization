import RequestProject.Vasiu.NativeGroupTranslationComposition

/-! Actual multiplication and inverse compatibility with native right
translations. These are morphism equalities for arbitrary test objects,
not identities checked only on field-valued points. They are the algebraic
input to descending operations along a cyclic quotient; no group structure
on that quotient is assumed. -/
noncomputable section
universe u v
open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
namespace VasiuICM
variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
variable {G T : C} [GrpObj G]

theorem native_comp_mulRight (f : T ⟶ G) (a : 𝟙_ C ⟶ G) :
    f ≫ (GrpObj.mulRight a).hom = f * (toUnit T ≫ a) := by
  have ht : f ≫ toUnit G = toUnit T := Subsingleton.elim _ _
  change f ≫ ((𝟙 G) * (toUnit G ≫ a)) = _
  rw [MonObj.comp_mul, Category.comp_id, ← Category.assoc, ht]

variable [BraidedCategory C] [IsCommMonObj G]

theorem native_mulRight_pair_mul (f g : T ⟶ G) (a b : 𝟙_ C ⟶ G) :
    (f ≫ (GrpObj.mulRight a).hom) * (g ≫ (GrpObj.mulRight b).hom) =
      (f * g) ≫ (GrpObj.mulRight (a*b)).hom := by
  rw [native_comp_mulRight,native_comp_mulRight,native_comp_mulRight,MonObj.comp_mul]
  exact mul_mul_mul_comm f (toUnit T ≫ a) g (toUnit T ≫ b)

theorem native_mulRight_inverse (f : T ⟶ G) (a : 𝟙_ C ⟶ G) :
    (f ≫ (GrpObj.mulRight a).hom)⁻¹ =
      f⁻¹ ≫ (GrpObj.mulRight a⁻¹).hom := by
  rw [native_comp_mulRight,native_comp_mulRight,GrpObj.comp_inv]
  exact mul_inv f (toUnit T ≫ a)

end VasiuICM
#print axioms VasiuICM.native_comp_mulRight
#print axioms VasiuICM.native_mulRight_pair_mul
#print axioms VasiuICM.native_mulRight_inverse

import RequestProject.Vasiu.NativeCommutativeTranslationOperations
import RequestProject.Crystalline.MultiplicationByN

/-! Multiplication by n on the ORIGINAL commutative group is invariant
under translation by an actual n-torsion section. -/
noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
namespace VasiuICM
universe u v
variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
variable [BraidedCategory C] {G : C} [GrpObj G] [IsCommMonObj G]

theorem native_torsionTranslation_mulByN (n : ℕ) (a : 𝟙_ C ⟶ G) (ha : a^n=1) :
    (GrpObj.mulRight a).hom ≫ (𝟙 G)^n = (𝟙 G)^n := by
  change ((𝟙 G)*(toUnit G ≫ a)) ≫ (𝟙 G)^n = (𝟙 G)^n
  rw [MonObj.comp_pow,Category.comp_id,mul_pow,← MonObj.comp_pow,
    ha,MonObj.comp_one,mul_one]

namespace CommGroupSchemeOver
variable {S : Scheme} (H : CommGroupSchemeOver S)
theorem torsionTranslation_mulByN (n : ℕ) (a : 𝟙_ (Over S) ⟶ H.overObj)
    (ha : a^n=1) :
    (GrpObj.mulRight a).hom.left ≫ H.mulByN n = H.mulByN n :=
  congrArg (fun f : H.overObj ⟶ H.overObj => f.left)
    (native_torsionTranslation_mulByN n a ha)
end CommGroupSchemeOver
end VasiuICM
#print axioms VasiuICM.native_torsionTranslation_mulByN
#print axioms VasiuICM.CommGroupSchemeOver.torsionTranslation_mulByN

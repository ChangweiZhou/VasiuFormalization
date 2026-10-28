import RequestProject.Vasiu.NestedCoefficientStageFlattening
import Mathlib.RingTheory.Smooth.StandardSmooth

/-! Literal coefficient enlargement and flattening retain the SAME specified
standard-smooth relative dimension. No dimension is inferred from smoothness. -/
noncomputable section
universe u v w
open scoped TensorProduct
namespace VasiuICM
variable {C : Type u} {R : Type v} {B : Type w}
  [CommRing C] [CommRing R] [Algebra C R]
  [CommRing B] [Algebra C B]

theorem standardSmooth_relativeDimension_coefficient_stage_mono
    (n : ℕ) {F G : Subalgebra C R} (hFG : F ≤ G)
    [Algebra.IsStandardSmoothOfRelativeDimension n F (F ⊗[C] B)] :
    Algebra.IsStandardSmoothOfRelativeDimension n G (G ⊗[C] B) := by
  letI : Algebra F G := (Subalgebra.inclusion hFG).toAlgebra
  letI : IsScalarTower C F G := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv (n := n)
    (R := G) (S := G ⊗[F] (F ⊗[C] B)) (T := G ⊗[C] B)
    (Algebra.TensorProduct.cancelBaseChange C F G G B)

theorem flattenCoefficientStage_standardSmooth_relativeDimension (n : ℕ)
    (D : Subalgebra C R) (E : Subalgebra D R)
    (h : Algebra.IsStandardSmoothOfRelativeDimension n E (E ⊗[C] B)) :
    Algebra.IsStandardSmoothOfRelativeDimension n (flattenCoefficientStage D E)
      ((flattenCoefficientStage D E) ⊗[C] B) := by
  exact h

end VasiuICM
#print axioms VasiuICM.standardSmooth_relativeDimension_coefficient_stage_mono
#print axioms VasiuICM.flattenCoefficientStage_standardSmooth_relativeDimension

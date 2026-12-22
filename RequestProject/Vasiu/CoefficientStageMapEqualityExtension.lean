import RequestProject.Vasiu.FiniteTypeMapEqualityCoefficientDescent
import RequestProject.Vasiu.CoefficientStageScalarMapExtension

noncomputable section
universe u v w z
open TensorProduct
namespace VasiuICM
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

theorem coefficientStageScalarMapExtension_eq_of_generators
    {B : Type w} {C : Type z} [CommRing B] [Algebra R B] [CommRing C] [Algebra R C]
    {A D : Subalgebra R S} (hAD : A ≤ D)
    (f g : A ⊗[R] C →ₐ[A] A ⊗[R] B)
    (heq : (coefficientStageMap hAD).comp
      ((f.restrictScalars R).comp Algebra.TensorProduct.includeRight) =
      (coefficientStageMap hAD).comp
      ((g.restrictScalars R).comp Algebra.TensorProduct.includeRight)) :
    coefficientStageScalarMapExtension hAD f = coefficientStageScalarMapExtension hAD g := by
  apply Algebra.TensorProduct.ext'
  intro d c
  rw [scalarTensorMap_tmul (coefficientStageScalarMapExtension hAD f) d c,
    scalarTensorMap_tmul (coefficientStageScalarMapExtension hAD g) d c,
    coefficientStageScalarMapExtension_one_tmul,
    coefficientStageScalarMapExtension_one_tmul]
  congr 1
  exact DFunLike.congr_fun heq c

/-- A witnessed equality persists on the SAME extended maps at every larger
coefficient stage. -/
theorem coefficientStageScalarMapExtension_eq_of_smaller_stage
    {B : Type w} {C : Type z} [CommRing B] [Algebra R B] [CommRing C] [Algebra R C]
    {A D E : Subalgebra R S} (hAD : A ≤ D) (hDE : D ≤ E)
    (f g : A ⊗[R] C →ₐ[A] A ⊗[R] B)
    (heq : (coefficientStageMap hAD).comp
      ((f.restrictScalars R).comp Algebra.TensorProduct.includeRight) =
      (coefficientStageMap hAD).comp
      ((g.restrictScalars R).comp Algebra.TensorProduct.includeRight)) :
    coefficientStageScalarMapExtension (hAD.trans hDE) f =
      coefficientStageScalarMapExtension (hAD.trans hDE) g := by
  apply coefficientStageScalarMapExtension_eq_of_generators
  have hc : (coefficientStageMap (B := B) hDE).comp (coefficientStageMap hAD) =
      coefficientStageMap (hAD.trans hDE) := by
    apply Algebra.TensorProduct.ext'
    intro a b
    rfl
  have hp := congrArg (fun k => (coefficientStageMap (B := B) hDE).comp k) heq
  try dsimp only at hp
  simpa only [← AlgHom.comp_assoc,hc] using! hp

/-- Finite-type source generators suffice to descend equality of two actual
scalar-linear maps, including composite diagram maps. -/
theorem finite_type_scalar_map_generator_equality_descends
    {B : Type w} [CommRing B] [Algebra R B]
    (n : ℕ) (I : Ideal (MvPolynomial (Fin n) R))
    (A : Subalgebra R S) (hA : A.FG)
    (f g : A ⊗[R] (MvPolynomial (Fin n) R ⧸ I) →ₐ[A] A ⊗[R] B)
    (heq : (tensorCoefficientMap A).comp (f.restrictScalars R) =
      (tensorCoefficientMap A).comp (g.restrictScalars R)) :
    ∃ (D : Subalgebra R S) (hAD : A ≤ D), D.FG ∧
      (coefficientStageMap hAD).comp
        ((f.restrictScalars R).comp Algebra.TensorProduct.includeRight) =
      (coefficientStageMap hAD).comp
        ((g.restrictScalars R).comp Algebra.TensorProduct.includeRight) := by
  have hc := congrArg (fun k => k.comp (Algebra.TensorProduct.includeRight :
    (MvPolynomial (Fin n) R ⧸ I) →ₐ[R] A ⊗[R] (MvPolynomial (Fin n) R ⧸ I))) heq
  try dsimp only at hc
  simp only [AlgHom.comp_assoc] at hc
  exact finite_type_map_equality_coefficients_descend n I A hA
    ((f.restrictScalars R).comp Algebra.TensorProduct.includeRight)
    ((g.restrictScalars R).comp Algebra.TensorProduct.includeRight) hc

end VasiuICM
#print axioms VasiuICM.coefficientStageScalarMapExtension_eq_of_smaller_stage
#print axioms VasiuICM.finite_type_scalar_map_generator_equality_descends

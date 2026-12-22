import RequestProject.Vasiu.FiniteTypeMapEqualityCoefficientDescent
import RequestProject.Vasiu.CoefficientStageScalarMapExtension

noncomputable section
universe u v w z
open TensorProduct
namespace VasiuICM
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

theorem coefficient_inverse_composition_ambient
    {B : Type w} {C : Type z} [CommRing B] [Algebra R B] [CommRing C] [Algebra R C]
    (A : Subalgebra R S)
    (f : A ⊗[R] C →ₐ[A] A ⊗[R] B)
    (h : A ⊗[R] B →ₐ[A] A ⊗[R] C)
    (e : S ⊗[R] C ≃ₐ[S] S ⊗[R] B)
    (hf : (tensorCoefficientMap A).comp (f.restrictScalars R) =
      (e.toAlgHom.restrictScalars R).comp (tensorCoefficientMap A))
    (hh : (tensorCoefficientMap A).comp (h.restrictScalars R) =
      (e.symm.toAlgHom.restrictScalars R).comp (tensorCoefficientMap A)) :
    (tensorCoefficientMap A).comp ((h.comp f).restrictScalars R) =
      tensorCoefficientMap A := by
  apply AlgHom.ext
  intro c
  have hh' : tensorCoefficientMap A (h (f c)) =
      e.symm (tensorCoefficientMap A (f c)) := DFunLike.congr_fun hh _
  have hf' : tensorCoefficientMap A (f c) =
      e (tensorCoefficientMap A c) := DFunLike.congr_fun hf _
  change tensorCoefficientMap A (h (f c)) = tensorCoefficientMap A c
  rw [hh',hf',e.symm_apply_apply]

/-- Descend one genuine inverse composition equation, with finite source
variables and no finiteness requirement on the other algebra. -/
theorem finite_type_one_inverse_equation_descends
    {B : Type w} [CommRing B] [Algebra R B]
    (n : ℕ) (I : Ideal (MvPolynomial (Fin n) R))
    (A : Subalgebra R S) (hA : A.FG)
    (f : A ⊗[R] (MvPolynomial (Fin n) R ⧸ I) →ₐ[A] A ⊗[R] B)
    (h : A ⊗[R] B →ₐ[A] A ⊗[R] (MvPolynomial (Fin n) R ⧸ I))
    (e : S ⊗[R] (MvPolynomial (Fin n) R ⧸ I) ≃ₐ[S] S ⊗[R] B)
    (hf : (tensorCoefficientMap A).comp (f.restrictScalars R) =
      (e.toAlgHom.restrictScalars R).comp (tensorCoefficientMap A))
    (hh : (tensorCoefficientMap A).comp (h.restrictScalars R) =
      (e.symm.toAlgHom.restrictScalars R).comp (tensorCoefficientMap A)) :
    ∃ (D : Subalgebra R S) (hAD : A ≤ D), D.FG ∧
      (coefficientStageMap hAD).comp
        (((h.comp f).restrictScalars R).comp Algebra.TensorProduct.includeRight) =
      (coefficientStageMap hAD).comp Algebra.TensorProduct.includeRight := by
  have heq := coefficient_inverse_composition_ambient A f h e hf hh
  have hc := congrArg (fun k => k.comp
    (Algebra.TensorProduct.includeRight :
      (MvPolynomial (Fin n) R ⧸ I) →ₐ[R] A ⊗[R] (MvPolynomial (Fin n) R ⧸ I))) heq
  try dsimp only at hc
  rw [AlgHom.comp_assoc] at hc
  exact finite_type_map_equality_coefficients_descend n I A hA
    (((h.comp f).restrictScalars R).comp Algebra.TensorProduct.includeRight)
    Algebra.TensorProduct.includeRight hc

end VasiuICM
#print axioms VasiuICM.coefficient_inverse_composition_ambient
#print axioms VasiuICM.finite_type_one_inverse_equation_descends

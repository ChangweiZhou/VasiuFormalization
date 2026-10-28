import RequestProject.Vasiu.CoefficientStageCommonInverseMaps
import RequestProject.Vasiu.CoefficientStageScalarMapExtension

/-! The SAME two descended maps become inverse after one common finite
coefficient enlargement. Both inverse equations are produced, not assumed. -/
noncomputable section
universe u v
open TensorProduct
namespace VasiuICM
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- Actual ambient inverse maps, descended over A, acquire BOTH inverse
identities over a common FG enlargement, retaining these same maps. -/
theorem finite_type_inverse_equations_descend
    (n m : ℕ) (I : Ideal (MvPolynomial (Fin n) R))
    (J : Ideal (MvPolynomial (Fin m) R))
    (A : Subalgebra R S) (hA : A.FG)
    (f : A ⊗[R] (MvPolynomial (Fin n) R ⧸ I) →ₐ[A]
      A ⊗[R] (MvPolynomial (Fin m) R ⧸ J))
    (h : A ⊗[R] (MvPolynomial (Fin m) R ⧸ J) →ₐ[A]
      A ⊗[R] (MvPolynomial (Fin n) R ⧸ I))
    (e : S ⊗[R] (MvPolynomial (Fin n) R ⧸ I) ≃ₐ[S]
      S ⊗[R] (MvPolynomial (Fin m) R ⧸ J))
    (hf : (tensorCoefficientMap A).comp (f.restrictScalars R) =
      (e.toAlgHom.restrictScalars R).comp (tensorCoefficientMap A))
    (hh : (tensorCoefficientMap A).comp (h.restrictScalars R) =
      (e.symm.toAlgHom.restrictScalars R).comp (tensorCoefficientMap A)) :
    ∃ (D : Subalgebra R S) (hAD : A ≤ D), D.FG ∧
      (coefficientStageScalarMapExtension hAD h).comp
        (coefficientStageScalarMapExtension hAD f) = AlgHom.id D _ ∧
      (coefficientStageScalarMapExtension hAD f).comp
        (coefficientStageScalarMapExtension hAD h) = AlgHom.id D _ := by
  obtain ⟨D₁,hA₁,hD₁,h₁⟩ := finite_type_one_inverse_equation_descends
    n I A hA f h e hf hh
  obtain ⟨D₂,hA₂,hD₂,h₂⟩ := finite_type_one_inverse_equation_descends
    m J A hA h f e.symm hh hf
  exact coefficient_stage_common_inverse_maps A D₁ D₂ hA₁ hA₂ hD₁ hD₂ f h h₁ h₂

end VasiuICM
#print axioms VasiuICM.finite_type_inverse_equations_descend

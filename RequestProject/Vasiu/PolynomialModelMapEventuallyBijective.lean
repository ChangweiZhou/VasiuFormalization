import RequestProject.Vasiu.CoefficientStageExtensionBijective
import RequestProject.Vasiu.FinitePresentationIsomorphismCoefficientDescent
import RequestProject.Vasiu.CoefficientStageMapEqualityExtension

/-! Eventual bijectivity of the SAME canonical tensor map, not a substitute isomorphism. -/
noncomputable section
universe u v
open TensorProduct
namespace VasiuICM
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

-- Mathlib Dec 2026: the tensor-map comparisons take longer to check; about a minute in all.
set_option maxHeartbeats 2000000 in
theorem polynomial_model_map_eventually_bijective
    (n m r s : ℕ)
    (p : Fin r → MvPolynomial (Fin n) R)
    (q : Fin s → MvPolynomial (Fin m) R)
    (f : (MvPolynomial (Fin n) R ⧸ Ideal.span (Set.range p)) →ₐ[R]
      (MvPolynomial (Fin m) R ⧸ Ideal.span (Set.range q)))
    (A : Subalgebra R S) (hA : A.FG)
    (hf : Function.Bijective (Algebra.TensorProduct.map (AlgHom.id S S) f)) :
    ∃ D : Subalgebra R S, A ≤ D ∧ D.FG ∧
      Function.Bijective (Algebra.TensorProduct.map (AlgHom.id D D) f) := by
  let e := AlgEquiv.ofBijective (Algebra.TensorProduct.map (AlgHom.id S S) f) hf
  obtain ⟨D,hAD,hD,eD,heD,heDinv⟩ :=
    finite_presentation_isomorphism_coefficients_descend n m r s p q A hA e
  let fD := Algebra.TensorProduct.map (AlgHom.id D D) f
  have heq : (tensorCoefficientMap D).comp (fD.restrictScalars R) =
      (tensorCoefficientMap D).comp (eD.toAlgHom.restrictScalars R) := by
    rw [heD]
    apply Algebra.TensorProduct.ext'
    intro d b
    rfl
  obtain ⟨E,hDE,hE,heqE⟩ := finite_type_scalar_map_generator_equality_descends
    n (Ideal.span (Set.range p)) D hD fD eD.toAlgHom heq
  have hext := coefficientStageScalarMapExtension_eq_of_generators hDE fD eD.toAlgHom heqE
  have hcanon : coefficientStageScalarMapExtension hDE fD =
      Algebra.TensorProduct.map (AlgHom.id E E) f :=
    coefficientStageScalarMapExtension_tensorMap hDE f
  refine ⟨E,hAD.trans hDE,hE,?_⟩
  rw [← hcanon,hext]
  exact coefficientStageScalarMapExtension_equiv_bijective hDE eD

end VasiuICM
#print axioms VasiuICM.polynomial_model_map_eventually_bijective

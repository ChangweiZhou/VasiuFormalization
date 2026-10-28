import RequestProject.Vasiu.FiniteTypeInverseEquationsDescent
import RequestProject.Vasiu.CoefficientStageAmbientSquare

/-! An actual isomorphism between scalar extensions of finite polynomial
presentations descends to one finite coefficient enlargement. Both directions
and inverse equations are constructed using the same maps. -/
noncomputable section
universe u v
open TensorProduct
namespace VasiuICM
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

theorem finite_presentation_isomorphism_coefficients_descend
    (n m r s : ℕ)
    (p : Fin r → MvPolynomial (Fin n) R)
    (q : Fin s → MvPolynomial (Fin m) R)
    (A : Subalgebra R S) (hA : A.FG)
    (e : S ⊗[R] (MvPolynomial (Fin n) R ⧸ Ideal.span (Set.range p)) ≃ₐ[S]
      S ⊗[R] (MvPolynomial (Fin m) R ⧸ Ideal.span (Set.range q))) :
    ∃ (D : Subalgebra R S), A ≤ D ∧ D.FG ∧
      ∃ e₀ : D ⊗[R] (MvPolynomial (Fin n) R ⧸ Ideal.span (Set.range p)) ≃ₐ[D]
        D ⊗[R] (MvPolynomial (Fin m) R ⧸ Ideal.span (Set.range q)),
        (tensorCoefficientMap D).comp (e₀.toAlgHom.restrictScalars R) =
          (e.toAlgHom.restrictScalars R).comp (tensorCoefficientMap D) ∧
        (tensorCoefficientMap D).comp (e₀.symm.toAlgHom.restrictScalars R) =
          (e.symm.toAlgHom.restrictScalars R).comp (tensorCoefficientMap D) := by
  obtain ⟨D,hAD,hD,fD,hfD⟩ :=
    finite_presentation_scalar_map_descends n r p A hA e.toAlgHom
  obtain ⟨E,hDE,hE,hE',hhE⟩ :=
    finite_presentation_scalar_map_descends m s q D hD e.symm.toAlgHom
  let fE := coefficientStageScalarMapExtension hDE fD
  have hfE := coefficientStageScalarMapExtension_ambient_square hDE fD e.toAlgHom hfD
  obtain ⟨K,hEK,hK,hleft,hright⟩ := finite_type_inverse_equations_descend
    n m (Ideal.span (Set.range p)) (Ideal.span (Set.range q)) E hE fE hE' e hfE hhE
  let fK := coefficientStageScalarMapExtension hEK fE
  let hK' := coefficientStageScalarMapExtension hEK hE'
  let eK := AlgEquiv.ofAlgHom fK hK' hright hleft
  refine ⟨K,hAD.trans (hDE.trans hEK),hK,eK,?_,?_⟩
  · exact coefficientStageScalarMapExtension_ambient_square hEK fE e.toAlgHom hfE
  · exact coefficientStageScalarMapExtension_ambient_square hEK hE' e.symm.toAlgHom hhE

end VasiuICM
#print axioms VasiuICM.finite_presentation_isomorphism_coefficients_descend

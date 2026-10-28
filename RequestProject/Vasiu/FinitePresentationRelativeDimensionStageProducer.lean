import RequestProject.Vasiu.FinitePresentationIsomorphismCoefficientDescent
import RequestProject.Vasiu.StandardSmoothRelativeDimensionNoetherianModel

/-! Actual eventual standard smoothness of the SAME relative dimension from standard smoothness after extension to the ambient
ring. The two coefficient enlargements are retained explicitly; no preselected
smooth model or finite-stage isomorphism is assumed. -/
noncomputable section
universe u v w z
open TensorProduct
namespace VasiuICM

private theorem polynomial_presentation_for_rel_dimension_stage
    (R : Type u) [CommRing R] (B : Type v) [CommRing B] [Algebra R B]
    [Algebra.FinitePresentation R B] :
    ∃ (n m : ℕ) (p : Fin m → MvPolynomial (Fin n) R),
      Nonempty ((MvPolynomial (Fin n) R ⧸ Ideal.span (Set.range p)) ≃ₐ[R] B) := by
  obtain ⟨n,I,e,hI⟩ := (Algebra.FinitePresentation.iff (R := R) (A := B)).mp inferInstance
  obtain ⟨m,p,hp⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hI
  refine ⟨n,m,p,?_⟩
  change Ideal.span (Set.range p) = I at hp
  rw [hp]
  exact ⟨e⟩

/-- Compare arbitrary finitely presented models, using actual descended
isomorphism existence rather than supplying a stage isomorphism as a premise. -/
theorem finite_presentation_rel_dimension_comparison_enlargement
    (d : ℕ) (R : Type u) [CommRing R] [IsNoetherianRing R]
    (S : Type v) [CommRing S] [Algebra R S]
    (B : Type w) [CommRing B] [Algebra R B] [Algebra.FinitePresentation R B]
    (B' : Type z) [CommRing B'] [Algebra R B'] [Algebra.IsStandardSmoothOfRelativeDimension d R B']
    (A : Subalgebra R S) (hA : A.FG)
    (e : S ⊗[R] B ≃ₐ[S] S ⊗[R] B') :
    ∃ E : Subalgebra R S, A ≤ E ∧ E.FG ∧ IsNoetherianRing E ∧
      Algebra.IsStandardSmoothOfRelativeDimension d E (E ⊗[R] B) := by
  letI : Algebra.IsStandardSmooth R B' :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth d
  obtain ⟨n,r,p,⟨ep⟩⟩ := polynomial_presentation_for_rel_dimension_stage R B
  obtain ⟨m,s,q,⟨eq⟩⟩ := polynomial_presentation_for_rel_dimension_stage R B'
  letI : Algebra.IsStandardSmoothOfRelativeDimension d R (MvPolynomial (Fin m) R ⧸ Ideal.span (Set.range q)) :=
    Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv (n := d) (R := R) (S := B')
      (T := MvPolynomial (Fin m) R ⧸ Ideal.span (Set.range q)) eq.symm
  let epS := Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[S] S) ep
  let eqS := Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[S] S) eq
  obtain ⟨E,hAE,hE,eE,heE,heE'⟩ :=
    finite_presentation_isomorphism_coefficients_descend
      n m r s p q A hA (epS.trans (e.trans eqS.symm))
  letI : Algebra.IsStandardSmoothOfRelativeDimension d E
      (E ⊗[R] (MvPolynomial (Fin n) R ⧸ Ideal.span (Set.range p))) :=
    Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv (n := d) (R := E)
      (S := E ⊗[R] (MvPolynomial (Fin m) R ⧸ Ideal.span (Set.range q)))
      (T := E ⊗[R] (MvPolynomial (Fin n) R ⧸ Ideal.span (Set.range p))) eE.symm
  exact ⟨E,hAE,hE,isNoetherianRing_of_fg hE,
    Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv (n := d) (R := E)
      (S := E ⊗[R] (MvPolynomial (Fin n) R ⧸ Ideal.span (Set.range p)))
      (T := E ⊗[R] B)
      (Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[E] E) ep)⟩

/-- The original finite presentation becomes smooth at a finite noetherian
coefficient stage because its actual ambient scalar extension is standard smooth of the same dimension. The
nested subalgebras record both genuine finite enlargements. -/
theorem finite_presentation_exists_actual_rel_dimension_stage
    (d : ℕ) (C : Type u) [CommRing C] [IsNoetherianRing C]
    (R : Type v) [CommRing R] [Algebra C R]
    (B : Type w) [CommRing B] [Algebra C B] [Algebra.FinitePresentation C B]
    [Algebra.IsStandardSmoothOfRelativeDimension d R (R ⊗[C] B)] :
    ∃ D : Subalgebra C R, D.FG ∧ IsNoetherianRing D ∧
      ∃ E : Subalgebra D R, E.FG ∧ IsNoetherianRing E ∧
        Algebra.IsStandardSmoothOfRelativeDimension d E (E ⊗[C] B) := by
  obtain ⟨D,B',hB',hDB',hD,hDn,hsm,⟨e⟩⟩ :=
    exists_standardSmooth_relativeDimension_noetherian_model_over_stage C R (R ⊗[C] B) d
  letI := hDn
  letI := hsm
  let ec : R ⊗[D] (D ⊗[C] B) ≃ₐ[R] R ⊗[D] B' :=
    (Algebra.TensorProduct.cancelBaseChange C D R R B).trans e.symm
  obtain ⟨E,hbot,hE,hEn,hEs⟩ := finite_presentation_rel_dimension_comparison_enlargement
    d D R (D ⊗[C] B) B' ⊥ Subalgebra.fg_bot ec
  letI := hEs
  exact ⟨D,hD,hDn,E,hE,hEn,
    Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv (n := d) (R := E)
      (S := E ⊗[D] (D ⊗[C] B)) (T := E ⊗[C] B) (Algebra.TensorProduct.cancelBaseChange C D E E B)⟩

end VasiuICM
#print axioms VasiuICM.finite_presentation_rel_dimension_comparison_enlargement
#print axioms VasiuICM.finite_presentation_exists_actual_rel_dimension_stage

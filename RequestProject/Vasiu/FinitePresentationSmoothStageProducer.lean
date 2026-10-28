import RequestProject.Vasiu.FinitePresentationEventuallySmooth
import RequestProject.Vasiu.SmoothNoetherianModelOverStage

/-! Actual eventual smoothness from smoothness after extension to the ambient
ring. The two coefficient enlargements are retained explicitly; no preselected
smooth model or finite-stage isomorphism is assumed. -/
noncomputable section
universe u v w z
open TensorProduct
namespace VasiuICM

private theorem polynomial_presentation_for_smooth_stage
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
theorem finite_presentation_smooth_comparison_enlargement
    (R : Type u) [CommRing R] [IsNoetherianRing R]
    (S : Type v) [CommRing S] [Algebra R S]
    (B : Type w) [CommRing B] [Algebra R B] [Algebra.FinitePresentation R B]
    (B' : Type z) [CommRing B'] [Algebra R B'] [Algebra.Smooth R B']
    (A : Subalgebra R S) (hA : A.FG)
    (e : S ⊗[R] B ≃ₐ[S] S ⊗[R] B') :
    ∃ E : Subalgebra R S, A ≤ E ∧ E.FG ∧ IsNoetherianRing E ∧
      Algebra.Smooth E (E ⊗[R] B) := by
  obtain ⟨n,r,p,⟨ep⟩⟩ := polynomial_presentation_for_smooth_stage R B
  obtain ⟨m,s,q,⟨eq⟩⟩ := polynomial_presentation_for_smooth_stage R B'
  letI : Algebra.Smooth R (MvPolynomial (Fin m) R ⧸ Ideal.span (Set.range q)) :=
    Algebra.Smooth.of_equiv (R := R) (A := B')
      (B := MvPolynomial (Fin m) R ⧸ Ideal.span (Set.range q)) eq.symm
  let epS := Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[S] S) ep
  let eqS := Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[S] S) eq
  obtain ⟨E,hAE,hE,hnoeth,hsm,eE,heE,heE'⟩ :=
    finite_presentation_eventually_smooth_of_ambient_comparison
      n m r s p q A hA (epS.trans (e.trans eqS.symm))
  letI := hsm
  exact ⟨E,hAE,hE,hnoeth,
    Algebra.Smooth.of_equiv (R := E)
      (A := E ⊗[R] (MvPolynomial (Fin n) R ⧸ Ideal.span (Set.range p)))
      (B := E ⊗[R] B)
      (Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[E] E) ep)⟩

/-- The original finite presentation becomes smooth at a finite noetherian
coefficient stage because its actual ambient scalar extension is smooth. The
nested subalgebras record both genuine finite enlargements. -/
theorem finite_presentation_exists_actual_smooth_stage
    (C : Type u) [CommRing C] [IsNoetherianRing C]
    (R : Type v) [CommRing R] [Algebra C R]
    (B : Type w) [CommRing B] [Algebra C B] [Algebra.FinitePresentation C B]
    [Algebra.Smooth R (R ⊗[C] B)] :
    ∃ D : Subalgebra C R, D.FG ∧ IsNoetherianRing D ∧
      ∃ E : Subalgebra D R, E.FG ∧ IsNoetherianRing E ∧
        Algebra.Smooth E (E ⊗[C] B) := by
  obtain ⟨D,B',hB',hDB',hD,hDn,hsm,⟨e⟩⟩ :=
    exists_smooth_noetherian_model_over_stage C R (R ⊗[C] B)
  letI := hDn
  letI := hsm
  let ec : R ⊗[D] (D ⊗[C] B) ≃ₐ[R] R ⊗[D] B' :=
    (Algebra.TensorProduct.cancelBaseChange C D R R B).trans e.symm
  obtain ⟨E,hbot,hE,hEn,hEs⟩ := finite_presentation_smooth_comparison_enlargement
    D R (D ⊗[C] B) B' ⊥ Subalgebra.fg_bot ec
  letI := hEs
  exact ⟨D,hD,hDn,E,hE,hEn,
    Algebra.Smooth.of_equiv (R := E) (A := E ⊗[D] (D ⊗[C] B))
      (B := E ⊗[C] B) (Algebra.TensorProduct.cancelBaseChange C D E E B)⟩

end VasiuICM
#print axioms VasiuICM.finite_presentation_smooth_comparison_enlargement
#print axioms VasiuICM.finite_presentation_exists_actual_smooth_stage

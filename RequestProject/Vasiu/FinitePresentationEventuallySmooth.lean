import RequestProject.Vasiu.FinitePresentationIsomorphismCoefficientDescent
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Adjoin.FG

/-! Smoothness of an existing finite-presentation model after actual finite
coefficient enlargement. The stage isomorphism is PRODUCED by descent of the
supplied ambient comparison, not assumed. -/
noncomputable section
universe u v
open TensorProduct
namespace VasiuICM
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

theorem finite_presentation_eventually_smooth_of_ambient_comparison
    [IsNoetherianRing R]
    (n m r s : ℕ)
    (p : Fin r → MvPolynomial (Fin n) R)
    (q : Fin s → MvPolynomial (Fin m) R)
    [Algebra.Smooth R (MvPolynomial (Fin m) R ⧸ Ideal.span (Set.range q))]
    (A : Subalgebra R S) (hA : A.FG)
    (e : S ⊗[R] (MvPolynomial (Fin n) R ⧸ Ideal.span (Set.range p)) ≃ₐ[S]
      S ⊗[R] (MvPolynomial (Fin m) R ⧸ Ideal.span (Set.range q))) :
    ∃ (D : Subalgebra R S), A ≤ D ∧ D.FG ∧ IsNoetherianRing D ∧
      Algebra.Smooth D
        (D ⊗[R] (MvPolynomial (Fin n) R ⧸ Ideal.span (Set.range p))) ∧
      ∃ e₀ : D ⊗[R] (MvPolynomial (Fin n) R ⧸ Ideal.span (Set.range p)) ≃ₐ[D]
        D ⊗[R] (MvPolynomial (Fin m) R ⧸ Ideal.span (Set.range q)),
        (tensorCoefficientMap D).comp (e₀.toAlgHom.restrictScalars R) =
          (e.toAlgHom.restrictScalars R).comp (tensorCoefficientMap D) ∧
        (tensorCoefficientMap D).comp (e₀.symm.toAlgHom.restrictScalars R) =
          (e.symm.toAlgHom.restrictScalars R).comp (tensorCoefficientMap D) := by
  obtain ⟨D,hAD,hD,e₀,he₀,he₀'⟩ :=
    finite_presentation_isomorphism_coefficients_descend n m r s p q A hA e
  exact ⟨D,hAD,hD,isNoetherianRing_of_fg hD,
    Algebra.Smooth.of_equiv (R := D)
      (A := D ⊗[R] (MvPolynomial (Fin m) R ⧸ Ideal.span (Set.range q)))
      (B := D ⊗[R] (MvPolynomial (Fin n) R ⧸ Ideal.span (Set.range p)))
      e₀.symm,e₀,he₀,he₀'⟩

end VasiuICM
#print axioms VasiuICM.finite_presentation_eventually_smooth_of_ambient_comparison

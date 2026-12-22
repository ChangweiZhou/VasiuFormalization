import RequestProject.Vasiu.FinitePolynomialCoefficientDescent
import RequestProject.Vasiu.PolynomialQuotientBaseChangeEquiv
import Mathlib.RingTheory.Adjoin.FG

/-! An actual finitely presented algebra has an explicit polynomial-quotient
model over a finitely generated integer subalgebra, with its genuine tensor
scalar extension isomorphic to the original algebra. -/
noncomputable section
universe u v
open scoped TensorProduct
namespace VasiuICM
variable {R : Type u} [CommRing R]
variable (B : Type v) [CommRing B] [Algebra R B] [Algebra.FinitePresentation R B]

theorem exists_finitePresentation_noetherian_polynomial_model :
    ∃ (n m : ℕ) (R0 : Subalgebra ℤ R), R0.FG ∧ IsNoetherianRing R0 ∧
      ∃ p0 : Fin m → MvPolynomial (Fin n) R0,
        Algebra.FinitePresentation R0
          (MvPolynomial (Fin n) R0 ⧸ Ideal.span (Set.range p0)) ∧
        Nonempty (R ⊗[R0] (MvPolynomial (Fin n) R0 ⧸ Ideal.span (Set.range p0)) ≃ₐ[R] B) := by
  classical
  obtain ⟨n,I,e,hI⟩ := (Algebra.FinitePresentation.iff (R := R) (A := B)).mp inferInstance
  obtain ⟨m,p,hp⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hI
  obtain ⟨R0,hR0,p0,hp0⟩ := exists_fg_int_subalgebra_polynomial_lifts p
  letI : IsNoetherianRing R0 := isNoetherianRing_of_fg hR0
  let I0 : Ideal (MvPolynomial (Fin n) R0) := Ideal.span (Set.range p0)
  have hmap : I0.map (MvPolynomial.map (algebraMap R0 R)) = I := by
    exact (polynomial_relation_span_map R0 p p0 hp0).trans hp
  have hfp : Algebra.FinitePresentation R0 (MvPolynomial (Fin n) R0 ⧸ I0) :=
    (Algebra.FinitePresentation.of_finiteType (R := R0) (A := MvPolynomial (Fin n) R0 ⧸ I0)).mp
      inferInstance
  have e' : (MvPolynomial (Fin n) R ⧸ I0.map (MvPolynomial.map (algebraMap R0 R))) ≃ₐ[R] B := by
    rw [hmap]
    exact e
  refine ⟨n,m,R0,hR0,inferInstance,p0,hfp,?_⟩
  exact ⟨(polynomialQuotientBaseChangeEquiv R (Fin n) I0).trans e'⟩

end VasiuICM
#print axioms VasiuICM.exists_finitePresentation_noetherian_polynomial_model

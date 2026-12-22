import RequestProject.Vasiu.FiniteFamilyPolynomialCoefficientDescent
import RequestProject.Vasiu.FinitePresentationNoetherianModel

/-! All algebras in an actual finite finitely-presented family have
polynomial-quotient models over ONE common finitely generated integer subalgebra.
This does not assert descent of any transition morphisms or cocycles. -/
noncomputable section
universe u v w
open scoped TensorProduct
namespace VasiuICM
variable {R : Type u} [CommRing R] {ι : Type v} [Fintype ι]
variable (B : ι → Type w) [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)]
  [∀ i, Algebra.FinitePresentation R (B i)]

theorem exists_finitePresentation_family_common_noetherian_model :
    ∃ R0 : Subalgebra ℤ R, R0.FG ∧ IsNoetherianRing R0 ∧
      ∀ i, ∃ (n m : ℕ) (p0 : Fin m → MvPolynomial (Fin n) R0),
        Algebra.FinitePresentation R0
          (MvPolynomial (Fin n) R0 ⧸ Ideal.span (Set.range p0)) ∧
        Nonempty (R ⊗[R0] (MvPolynomial (Fin n) R0 ⧸ Ideal.span (Set.range p0)) ≃ₐ[R] B i) := by
  classical
  have hpres (i : ι) := (Algebra.FinitePresentation.iff (R := R) (A := B i)).mp inferInstance
  choose n I e hI using hpres
  have hgen (i : ι) := Submodule.fg_iff_exists_fin_generating_family.mp (hI i)
  choose m p hp using hgen
  obtain ⟨R0,hR0,p0,hp0⟩ := exists_fg_int_subalgebra_polynomial_family_lifts
    (fun i => Fin (n i)) (fun i => Fin (m i)) p
  letI : IsNoetherianRing R0 := isNoetherianRing_of_fg hR0
  refine ⟨R0,hR0,inferInstance,?_⟩
  intro i
  let I0 : Ideal (MvPolynomial (Fin (n i)) R0) := Ideal.span (Set.range (p0 i))
  have hmap : I0.map (MvPolynomial.map (algebraMap R0 R)) = I i := by
    exact (polynomial_relation_span_map R0 (p i) (p0 i) (hp0 i)).trans (hp i)
  have hfp : Algebra.FinitePresentation R0 (MvPolynomial (Fin (n i)) R0 ⧸ I0) :=
    (Algebra.FinitePresentation.of_finiteType (R := R0)
      (A := MvPolynomial (Fin (n i)) R0 ⧸ I0)).mp inferInstance
  have e' : (MvPolynomial (Fin (n i)) R ⧸ I0.map (MvPolynomial.map (algebraMap R0 R))) ≃ₐ[R] B i := by
    rw [hmap]
    exact e i
  exact ⟨n i,m i,p0 i,hfp,⟨(polynomialQuotientBaseChangeEquiv R (Fin (n i)) I0).trans e'⟩⟩

end VasiuICM
#print axioms VasiuICM.exists_finitePresentation_family_common_noetherian_model

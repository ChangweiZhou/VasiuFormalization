import RequestProject.Vasiu.ProjectiveIdealFiniteHomogeneousGenerators
import RequestProject.Vasiu.ProjectiveIdealChartQuotientSections
import RequestProject.Vasiu.HomogeneousQuotientLocalizedChartKernel

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra

/-- A finite homogeneous polynomial quotient presents the actual section
rings of the SAME closed subscheme on every standard chart. The codomain
is the literal degree-zero image in the localized polynomial quotient;
the original section map has its actual fraction readback. -/
theorem projectiveIdeal_exists_actual_localized_quotient_chart_comparisons
    {R σ : Type u} [CommRing R] [IsNoetherianRing R] [Fintype σ]
    (I : (Proj (MvPolynomial.homogeneousSubmodule σ R)).IdealSheafData) :
    ∃ (κ : Type u) (_ : Fintype κ) (d : κ → ℕ) (F : κ → MvPolynomial σ R)
      (hF : ∀ a, (F a).IsHomogeneous (d a)),
      (∀ i, Ideal.span (Set.range (fun a => homogeneousPolynomialChartElement (d a) (F a) (hF a) i)) =
        polynomialProjectiveIdealChart I i) ∧
      ∀ i, ∃ E : Γ(I.subscheme,I.subschemeι ⁻¹ᵁ
          Proj.basicOpen (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i)) ≃+*
        (homogeneousQuotientLocalizedChartMap (Ideal.span (Set.range F)) i).range,
        ∀ z, (E (projectiveIdealChartSectionMap (MvPolynomial.homogeneousSubmodule σ R) I
          (MvPolynomial.X i) (MvPolynomial.isHomogeneous_X R i) one_pos z) :
            PolynomialQuotientChartLocalization (Ideal.span (Set.range F)) i) =
          homogeneousQuotientLocalizedChartMap (Ideal.span (Set.range F)) i z := by
  obtain ⟨κ,hκ,d,F,hF,hgen⟩ := projectiveIdeal_exists_finite_homogeneous_chart_generators I
  letI : Fintype κ := hκ
  refine ⟨κ,hκ,d,F,hF,hgen,?_⟩
  intro i
  obtain ⟨Es,hEs⟩ := exists_projectiveIdealChart_quotient_sections_equiv
    (MvPolynomial.homogeneousSubmodule σ R) I (MvPolynomial.X i)
    (MvPolynomial.isHomogeneous_X R i) one_pos
  have hqr : ∃ Eq : (Away (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i) ⧸
        polynomialProjectiveIdealChart I i) ≃+*
        (homogeneousQuotientLocalizedChartMap (Ideal.span (Set.range F)) i).range,
      ∀ z, (Eq (Ideal.Quotient.mk _ z) : PolynomialQuotientChartLocalization
          (Ideal.span (Set.range F)) i) =
        homogeneousQuotientLocalizedChartMap (Ideal.span (Set.range F)) i z := by
    rw [← hgen i]
    exact exists_homogeneousQuotientLocalizedChart_equiv_range d F hF i
  obtain ⟨Eq,hEq⟩ := hqr
  refine ⟨Es.symm.trans Eq,?_⟩
  intro z
  rw [← hEs z]
  simpa only [RingEquiv.trans_apply,RingEquiv.symm_apply_apply] using! hEq z

end VasiuICM
#print axioms VasiuICM.projectiveIdeal_exists_actual_localized_quotient_chart_comparisons

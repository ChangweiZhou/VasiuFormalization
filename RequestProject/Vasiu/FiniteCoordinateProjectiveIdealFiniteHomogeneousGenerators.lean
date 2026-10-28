import RequestProject.Vasiu.FiniteCoordinateProjectiveIdealAllChartDenominator
import RequestProject.Vasiu.FiniteCoordinatePolynomialProjectiveChartNoetherian

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace VasiuICM.FiniteCoordinate
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The SAME actual projective ideal sheaf admits a finite homogeneous
family whose literal dehomogenizations generate EVERY chart ideal.
This is ideal equality, not a radical or point-set presentation. -/
theorem projectiveIdeal_exists_finite_homogeneous_chart_generators
    {R : Type u} {ι : Type} [CommRing R] [IsNoetherianRing R] [Fintype ι]
    (I : (Proj (MvPolynomial.homogeneousSubmodule ι R)).IdealSheafData) :
    ∃ (κ : Type) (_ : Fintype κ) (d : κ → ℕ) (F : κ → MvPolynomial ι R)
      (hF : ∀ a, (F a).IsHomogeneous (d a)),
      ∀ i, Ideal.span (Set.range (fun a => homogeneousPolynomialChartElement (d a) (F a) (hF a) i)) =
        polynomialProjectiveIdealChart I i := by
  classical
  have hg : ∀ i, ∃ (n : ℕ)
      (z : Fin n → Away (MvPolynomial.homogeneousSubmodule ι R) (MvPolynomial.X i)),
      Ideal.span (Set.range z) = polynomialProjectiveIdealChart I i := by
    intro i
    letI := polynomialProjectiveChart_isNoetherian R ι i
    exact Submodule.fg_iff_exists_fin_generating_family.mp
      (polynomialProjectiveIdealChart I i).fg_of_isNoetherianRing
  choose n z hz using hg
  have hlift : ∀ i a, ∃ (d : ℕ) (F : MvPolynomial ι R) (hF : F.IsHomogeneous d),
      (∀ j, homogeneousPolynomialChartElement d F hF j ∈ polynomialProjectiveIdealChart I j) ∧
      homogeneousPolynomialChartElement d F hF i = z i a := by
    intro i a
    apply projectiveIdeal_chart_element_has_global_homogeneous_numerator I i (z i a)
    rw [← hz i]
    exact Ideal.subset_span ⟨a,rfl⟩
  choose d F hF hall hread using hlift
  let κ := Σ i, Fin (n i)
  refine ⟨κ,inferInstance,(fun a => d a.1 a.2),(fun a => F a.1 a.2),
    (fun a => hF a.1 a.2),?_⟩
  intro i
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact hall a.1 a.2 i
  · rw [← hz i]
    apply Ideal.span_le.mpr
    rintro _ ⟨a,rfl⟩
    rw [← hread i a]
    exact Ideal.subset_span ⟨⟨i,a⟩,rfl⟩

end VasiuICM.FiniteCoordinate
#print axioms VasiuICM.FiniteCoordinate.projectiveIdeal_exists_finite_homogeneous_chart_generators

import RequestProject.Vasiu.FinitePresentationRelativeDimensionStageProducer
import RequestProject.Vasiu.NestedCoefficientStageFlattening
import RequestProject.Vasiu.RelativeDimensionCoefficientStageMonotonicity
import RequestProject.Vasiu.FiniteCoefficientStageUpperBound

/-! One actual finite noetherian coefficient stage makes every member of a
finite family of fixed finitely presented models standard smooth of the SAME relative dimension. Ambient standard smoothness of that dimension
produces each stage; finite upper bounds combine them. No gluing is asserted. -/
noncomputable section
universe u v w z
open scoped TensorProduct
namespace VasiuICM

theorem finite_family_exists_actual_common_relative_dimension_stage
    (d : ℕ) (C : Type u) [CommRing C] [IsNoetherianRing C]
    (R : Type v) [CommRing R] [Algebra C R]
    {ι : Type z} [Fintype ι]
    (B : ι → Type w) [∀ i, CommRing (B i)] [∀ i, Algebra C (B i)]
    [∀ i, Algebra.FinitePresentation C (B i)]
    [∀ i, Algebra.IsStandardSmoothOfRelativeDimension d R (R ⊗[C] B i)]
    (A : Subalgebra C R) (hA : A.FG) :
    ∃ D : Subalgebra C R, A ≤ D ∧ D.FG ∧ IsNoetherianRing D ∧
      ∀ i, Algebra.IsStandardSmoothOfRelativeDimension d D (D ⊗[C] B i) := by
  classical
  have hind (i : ι) : ∃ F : Subalgebra C R, F.FG ∧
      Algebra.IsStandardSmoothOfRelativeDimension d F (F ⊗[C] B i) := by
    obtain ⟨D,hD,hDn,E,hE,hEn,hsm⟩ :=
      finite_presentation_exists_actual_rel_dimension_stage d C R (B i)
    exact ⟨flattenCoefficientStage D E,flattenCoefficientStage_fg D hD E hE,
      flattenCoefficientStage_standardSmooth_relativeDimension d D E hsm⟩
  choose F hF hsm using hind
  obtain ⟨D,hAD,hD,hFD⟩ := finite_coefficient_stages_common_upper_bound A hA F hF
  refine ⟨D,hAD,hD,isNoetherianRing_of_fg hD,?_⟩
  intro i
  letI := hsm i
  exact standardSmooth_relativeDimension_coefficient_stage_mono (B := B i) d (hFD i)

end VasiuICM
#print axioms VasiuICM.finite_family_exists_actual_common_relative_dimension_stage

import RequestProject.Vasiu.FinitePresentationSmoothStageProducer
import RequestProject.Vasiu.NestedCoefficientStageFlattening
import RequestProject.Vasiu.SmoothCoefficientStageMonotonicity
import RequestProject.Vasiu.FiniteCoefficientStageUpperBound

/-! One actual finite noetherian coefficient stage makes every member of a
finite family of fixed finitely presented models smooth. Ambient smoothness
produces each stage; finite upper bounds combine them. No gluing is asserted. -/
noncomputable section
universe u v w z
open scoped TensorProduct
namespace VasiuICM

theorem finite_family_exists_actual_common_smooth_stage
    (C : Type u) [CommRing C] [IsNoetherianRing C]
    (R : Type v) [CommRing R] [Algebra C R]
    {ι : Type z} [Fintype ι]
    (B : ι → Type w) [∀ i, CommRing (B i)] [∀ i, Algebra C (B i)]
    [∀ i, Algebra.FinitePresentation C (B i)]
    [∀ i, Algebra.Smooth R (R ⊗[C] B i)]
    (A : Subalgebra C R) (hA : A.FG) :
    ∃ D : Subalgebra C R, A ≤ D ∧ D.FG ∧ IsNoetherianRing D ∧
      ∀ i, Algebra.Smooth D (D ⊗[C] B i) := by
  classical
  have hind (i : ι) : ∃ F : Subalgebra C R, F.FG ∧
      Algebra.Smooth F (F ⊗[C] B i) := by
    obtain ⟨D,hD,hDn,E,hE,hEn,hsm⟩ :=
      finite_presentation_exists_actual_smooth_stage C R (B i)
    exact ⟨flattenCoefficientStage D E,flattenCoefficientStage_fg D hD E hE,
      flattenCoefficientStage_smooth D E hsm⟩
  choose F hF hsm using hind
  obtain ⟨D,hAD,hD,hFD⟩ := finite_coefficient_stages_common_upper_bound A hA F hF
  refine ⟨D,hAD,hD,isNoetherianRing_of_fg hD,?_⟩
  intro i
  letI := hsm i
  exact smooth_coefficient_stage_mono (B := B i) (hFD i)

end VasiuICM
#print axioms VasiuICM.finite_family_exists_actual_common_smooth_stage

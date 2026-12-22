import RequestProject.Vasiu.OriginalRelativeDimensionRefinedModelProducer
import RequestProject.Vasiu.OriginalFiniteAffineModelsCommonSmoothStage
import RequestProject.Vasiu.SmoothCoefficientStageMonotonicity

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! ONE chosen model family contains every original affine open AND every
chosen standard-relative-dimension-one principal refinement. Ordinary
smoothness holds for all models; standard smooth relative dimension ONE is
asserted only on the refined-piece subfamily. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))
variable {ι : Type v} [Fintype ι]

def mixedStandardPrincipalFamily (U : ι → A.carrier.affineOpens)
    (s : ∀ i, Finset Γ(A.carrier,(U i).1)) :
    (ι ⊕ (Σ i, (s i))) → A.carrier.affineOpens :=
  Sum.elim U (A.standardPrincipalRefinementFamily U s)

def FiniteAffineFamilyHasMixedRelOneModels (U : ι → A.carrier.affineOpens) : Prop :=
  ∃ s : ∀ i, Finset Γ(A.carrier,(U i).1),
    (∀ i, Ideal.span (s i : Set Γ(A.carrier,(U i).1)) = ⊤) ∧
    ∃ R0 : Subalgebra ℤ R, R0.FG ∧ IsNoetherianRing R0 ∧
      ∃ M : A.FiniteAffineFamilyPolynomialModelData (A.mixedStandardPrincipalFamily U s) R0,
        ∃ D : Subalgebra R0 R, D.FG ∧ IsNoetherianRing D ∧
          (∀ k : ι ⊕ (Σ i, (s i)), Algebra.Smooth D (D ⊗[R0] M.model k)) ∧
          (∀ j : Σ i, (s i),
            Algebra.IsStandardSmoothOfRelativeDimension 1 D
              (D ⊗[R0] M.model (Sum.inr j)))

theorem finiteAffineFamily_exists_mixed_relOne_models
    [SmoothOfRelativeDimension 1 A.hom] (U : ι → A.carrier.affineOpens) :
    A.FiniteAffineFamilyHasMixedRelOneModels U := by
  classical
  have hcover (i : ι) := A.affineAtlas_finite_standardSmooth_relOne_principal_cover (U i)
  choose s hs hrel using hcover
  let V := A.mixedStandardPrincipalFamily U s
  obtain ⟨R0,hR0,hnoeth,hmodel⟩ := A.finiteAffineFamily_common_noetherian_models V
  letI := hnoeth
  let M := Classical.choice (A.nonempty_finiteAffineFamilyPolynomialModelData V R0 hmodel)
  obtain ⟨D₀,hbot,hD₀,hD₀n,hD₀s⟩ := A.finite_affine_models_common_smooth_stage
    R0 V M.model M.iso ⊥ Subalgebra.fg_bot
  have hpiece (j : Σ i, (s i)) :
      Algebra.IsStandardSmoothOfRelativeDimension 1 R
        (R ⊗[R0] M.model (Sum.inr j)) := by
    letI := A.hom.sectionsAlgebra (U j.1).1
    letI := A.hom.sectionsAlgebra (V (Sum.inr j)).1
    letI : Algebra.IsStandardSmoothOfRelativeDimension 1 R
        Γ(A.carrier,(V (Sum.inr j)).1) :=
      A.affineAtlas_principal_sections_standardSmooth_relativeDimension 1 (U j.1) j.2
        (hrel j.1 j.2 j.2.property)
    exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv (n := 1) (R := R)
      (S := Γ(A.carrier,(V (Sum.inr j)).1))
      (T := R ⊗[R0] M.model (Sum.inr j)) (M.iso (Sum.inr j)).symm
  letI := hpiece
  obtain ⟨D,hD₀D,hD,hDn,hDs⟩ := finite_family_exists_actual_common_relative_dimension_stage
    1 R0 R (fun j : Σ i, (s i) => M.model (Sum.inr j)) D₀ hD₀
  refine ⟨s,hs,R0,hR0,hnoeth,M,D,hD,hDn,?_,hDs⟩
  intro k
  letI := hD₀s k
  exact smooth_coefficient_stage_mono (B := M.model k) hD₀D

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.finiteAffineFamily_exists_mixed_relOne_models

import RequestProject.Vasiu.FiniteFamilyActualRelativeDimensionStage
import RequestProject.Vasiu.OriginalPrincipalSectionsRelativeDimension

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Refine every member of an actual finite original affine family into
finitely many standard-smooth relative-dimension-one principal pieces. Any
chosen actual fp models of all these pieces become relative-dimension-one
standard smooth over ONE actual finite noetherian stage. -/
noncomputable section
universe u v w z
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))

theorem finite_affine_principal_section_models_common_relOne_stage
    [SmoothOfRelativeDimension 1 A.hom]
    (C : Type v) [CommRing C] [IsNoetherianRing C] [Algebra C R]
    {ι : Type z} [Fintype ι] (U : ι → A.carrier.affineOpens)
    (C₁ : Subalgebra C R) (hC₁ : C₁.FG) :
    ∃ s : ∀ i, Finset Γ(A.carrier,(U i).1),
      (∀ i, Ideal.span (s i : Set Γ(A.carrier,(U i).1)) = ⊤) ∧
      ∀ (B : (Σ i, (s i)) → Type w) [∀ j, CommRing (B j)] [∀ j, Algebra C (B j)]
        [∀ j, Algebra.FinitePresentation C (B j)],
        (∀ j : Σ i, (s i),
          letI := A.hom.sectionsAlgebra
            (A.carrier.basicOpen (j.2 : Γ(A.carrier,(U j.1).1)))
          R ⊗[C] B j ≃ₐ[R]
            Γ(A.carrier,A.carrier.basicOpen (j.2 : Γ(A.carrier,(U j.1).1)))) →
        ∃ D : Subalgebra C R, C₁ ≤ D ∧ D.FG ∧ IsNoetherianRing D ∧
          ∀ j, Algebra.IsStandardSmoothOfRelativeDimension 1 D (D ⊗[C] B j) := by
  classical
  have hcover (i : ι) := A.affineAtlas_finite_standardSmooth_relOne_principal_cover (U i)
  choose s hs hrel using hcover
  refine ⟨s,hs,?_⟩
  intro B _ _ _ e
  have hsm (j : Σ i, (s i)) :
      Algebra.IsStandardSmoothOfRelativeDimension 1 R (R ⊗[C] B j) := by
    letI := A.hom.sectionsAlgebra (U j.1).1
    letI := A.hom.sectionsAlgebra
      (A.carrier.basicOpen (j.2 : Γ(A.carrier,(U j.1).1)))
    letI : Algebra.IsStandardSmoothOfRelativeDimension 1 R
        Γ(A.carrier,A.carrier.basicOpen (j.2 : Γ(A.carrier,(U j.1).1))) :=
      A.affineAtlas_principal_sections_standardSmooth_relativeDimension 1 (U j.1) j.2
        (hrel j.1 j.2 j.2.property)
    exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv (n := 1) (R := R)
      (S := Γ(A.carrier,A.carrier.basicOpen (j.2 : Γ(A.carrier,(U j.1).1))))
      (T := R ⊗[C] B j) (e j).symm
  letI := hsm
  exact finite_family_exists_actual_common_relative_dimension_stage 1 C R B C₁ hC₁

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.finite_affine_principal_section_models_common_relOne_stage

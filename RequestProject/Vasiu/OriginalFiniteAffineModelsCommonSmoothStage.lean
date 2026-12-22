import RequestProject.Vasiu.FiniteFamilyActualSmoothStage
import RequestProject.Vasiu.OriginalAffineAtlasSmooth

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! All members of a finite family of chosen original affine-chart models
become smooth over ONE genuine finite noetherian coefficient stage. This does
not yet construct or glue a descended scheme or prove descended properness. -/
noncomputable section
universe u v w z
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))

theorem finite_affine_models_common_smooth_stage
    (C : Type v) [CommRing C] [IsNoetherianRing C] [Algebra C R]
    {ι : Type z} [Fintype ι] (U : ι → A.carrier.affineOpens)
    (B : ι → Type w) [∀ i, CommRing (B i)] [∀ i, Algebra C (B i)]
    [∀ i, Algebra.FinitePresentation C (B i)]
    (e : ∀ i, letI := A.hom.sectionsAlgebra (U i).1
      R ⊗[C] B i ≃ₐ[R] Γ(A.carrier,(U i).1))
    (C₁ : Subalgebra C R) (hC₁ : C₁.FG) :
    ∃ D : Subalgebra C R, C₁ ≤ D ∧ D.FG ∧ IsNoetherianRing D ∧
      ∀ i, Algebra.Smooth D (D ⊗[C] B i) := by
  have hsm (i : ι) : Algebra.Smooth R (R ⊗[C] B i) := by
    letI := A.hom.sectionsAlgebra (U i).1
    letI : Algebra.Smooth R Γ(A.carrier,(U i).1) := A.affineAtlas_sections_smooth (U i)
    exact Algebra.Smooth.of_equiv (R := R) (A := Γ(A.carrier,(U i).1))
      (B := R ⊗[C] B i) (e i).symm
  letI := hsm
  exact finite_family_exists_actual_common_smooth_stage C R B C₁ hC₁

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.finite_affine_models_common_smooth_stage

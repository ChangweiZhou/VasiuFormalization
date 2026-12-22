import RequestProject.Vasiu.OriginalAffineAtlasSmooth
import RequestProject.Vasiu.SmoothNoetherianModelOverStage

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! An original smooth affine chart has a genuine smooth noetherian model
after enlarging any prescribed noetherian coefficient stage. Compatibility
between different charts, transition maps, and properness remain separate. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))

theorem affineAtlas_exists_smooth_noetherian_model_over_stage
    (C : Type v) [CommRing C] [IsNoetherianRing C] [Algebra C R]
    (U : A.carrier.affineOpens) :
    letI := A.hom.sectionsAlgebra U.1
    ∃ (D : Subalgebra C R) (B₀ : Type u) (_ : CommRing B₀) (_ : Algebra D B₀),
      D.FG ∧ IsNoetherianRing D ∧ Algebra.Smooth D B₀ ∧
      Nonempty (R ⊗[D] B₀ ≃ₐ[R] Γ(A.carrier,U.1)) := by
  letI := A.hom.sectionsAlgebra U.1
  letI : Algebra.Smooth R Γ(A.carrier,U.1) := A.affineAtlas_sections_smooth U
  exact exists_smooth_noetherian_model_over_stage C R Γ(A.carrier,U.1)

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.affineAtlas_exists_smooth_noetherian_model_over_stage

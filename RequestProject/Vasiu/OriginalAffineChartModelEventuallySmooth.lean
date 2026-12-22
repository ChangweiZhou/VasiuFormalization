import RequestProject.Vasiu.OriginalAffineAtlasSmooth
import RequestProject.Vasiu.FinitePresentationSmoothStageProducer

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! A chosen finitely presented model of an original affine chart becomes
smooth after actual finite coefficient enlargement. Its ambient smoothness is
derived from the original scheme, not supplied as a model hypothesis. This is
an individual-chart result, not simultaneous atlas gluing. -/
noncomputable section
universe u v w
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))

theorem affineAtlas_fixed_model_eventually_smooth
    (C : Type v) [CommRing C] [IsNoetherianRing C] [Algebra C R]
    (B₀ : Type w) [CommRing B₀] [Algebra C B₀] [Algebra.FinitePresentation C B₀]
    (U : A.carrier.affineOpens)
    (e : letI := A.hom.sectionsAlgebra U.1
      R ⊗[C] B₀ ≃ₐ[R] Γ(A.carrier,U.1)) :
    ∃ D : Subalgebra C R, D.FG ∧ IsNoetherianRing D ∧
      ∃ E : Subalgebra D R, E.FG ∧ IsNoetherianRing E ∧
        Algebra.Smooth E (E ⊗[C] B₀) := by
  letI := A.hom.sectionsAlgebra U.1
  letI : Algebra.Smooth R Γ(A.carrier,U.1) := A.affineAtlas_sections_smooth U
  letI : Algebra.Smooth R (R ⊗[C] B₀) :=
    Algebra.Smooth.of_equiv (R := R) (A := Γ(A.carrier,U.1))
      (B := R ⊗[C] B₀) e.symm
  exact finite_presentation_exists_actual_smooth_stage C R B₀

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.affineAtlas_fixed_model_eventually_smooth

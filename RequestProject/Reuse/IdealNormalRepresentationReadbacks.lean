import RequestProject.Reuse.IdealNormalRepresentationLinearization

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (I : Ideal A) (σ : A →+* A)
  (F1 : I →ₛₗ[σ] A) (θ : A) (l t : Type*) [Fintype l] [Fintype t]
local notation "P" => ((l → A) × (t → A))

theorem idealNormalRepresentation_decomposition (U : P ≃ₗ[A] P) (v : P) :
    idealNormalRepresentation A σ l t U v =
      idealNormalSubmoduleDivided A I σ F1 l t U
        (idealNormalCoordinateEquiv A I l t (v.1,0)) +
      idealNormalFrobenius A σ θ l t U (0,v.2) := by
  rw [idealNormalSubmoduleDivided_coordinate]
  change U _ = U _ + U _
  rw [← map_add]
  apply congrArg U
  apply Prod.ext <;> funext i
  · change 1 * σ (v.1 i) = σ (v.1 i) + θ * σ 0
    rw [one_mul,map_zero,mul_zero,add_zero]
  · change σ (v.2 i) = F1 0 + σ (v.2 i)
    rw [map_zero,zero_add]

theorem idealNormalRepresentationLinearization_operator_readback (U : P ≃ₗ[A] P) (a : A) (v : P) :
    idealNormalRepresentationLinearization A σ l t U (ringHomTensorTmul A A σ P a v) =
      a • (idealNormalSubmoduleDivided A I σ F1 l t U
        (idealNormalCoordinateEquiv A I l t (v.1,0)) + idealNormalFrobenius A σ θ l t U (0,v.2)) := by
  rw [idealNormalRepresentationLinearization_tmul,idealNormalRepresentation_decomposition A I σ F1 θ]

end VasiuICM

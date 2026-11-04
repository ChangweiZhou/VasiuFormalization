import RequestProject.Reuse.IdealNormalRepresentationReadbacks
import RequestProject.Reuse.IdealNormalGivenRepresentation

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (I : Ideal A) (σ : A →+* A)
  (D : I →ₛₗ[σ] A) (θ : A) (l t : Type*) [Fintype l] [Fintype t]
local notation "P" => ((l → A) × (t → A))

theorem idealNormalGivenRepresentation_normal (U : P ≃ₗ[A] P) :
    idealNormalGivenRepresentation A I σ l t
      (idealNormalSubmoduleDivided A I σ D l t U)
      (idealNormalFrobenius A σ θ l t U) =
      idealNormalRepresentation A σ l t U := by
  apply LinearMap.ext
  intro v
  exact (idealNormalRepresentation_decomposition A I σ D θ l t U v).symm

end VasiuICM

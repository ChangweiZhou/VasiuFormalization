import RequestProject.Reuse.IdealNormalGivenAutomorphismReadback
import RequestProject.Reuse.IdealNormalGivenOperatorsUnique
import RequestProject.Reuse.IdealNormalRepresentationReadbacks

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (I : Ideal A) (σ : A →+* A) (l t : Type*) [Fintype l] [Fintype t]
local notation "P" => ((l → A) × (t → A))
local notation "Q" => LinearMap.range (idealNormalInclusion A I l t)
variable (F1 : I →ₛₗ[σ] A) (D : (LinearMap.range (idealNormalInclusion A I l t)) →ₛₗ[σ] ((l → A) × (t → A))) (F : ((l → A) × (t → A)) →ₛₗ[σ] ((l → A) × (t → A)))
  (hact : ∀ (a : I) (v : ((l → A) × (t → A))), D (idealNormalSubmoduleScalarElement A I l t a v) = F1 a • F v)
  (hD : Submodule.span A (Set.range D) = ⊤)

theorem idealNormalConstructed_givenRepresentation (θ : A) (U : P ≃ₗ[A] P) :
    idealNormalGivenRepresentation A I σ l t
      (idealNormalSubmoduleDivided A I σ F1 l t U) (idealNormalFrobenius A σ θ l t U) =
      idealNormalRepresentation A σ l t U := by
  apply LinearMap.ext
  intro v
  exact (idealNormalRepresentation_decomposition A I σ F1 θ l t U v).symm

theorem idealNormalGivenOperators_recover (θ : A)
    (hθ : ∀ a : I, σ (a : A) = θ * F1 a) (e : I) (he : F1 e = 1) :
    idealNormalSubmoduleDivided A I σ F1 l t (idealNormalGivenAutomorphism A I σ l t F1 D F hact hD) = D ∧
    idealNormalFrobenius A σ θ l t (idealNormalGivenAutomorphism A I σ l t F1 D F hact hD) = F := by
  let U := idealNormalGivenAutomorphism A I σ l t F1 D F hact hD
  have hc := idealNormalSubmoduleDivided_ideal_action A I σ F1 θ l t hθ U
  have hr : idealNormalGivenRepresentation A I σ l t
      (idealNormalSubmoduleDivided A I σ F1 l t U) (idealNormalFrobenius A σ θ l t U) =
      idealNormalGivenRepresentation A I σ l t D F := by
    rw [idealNormalConstructed_givenRepresentation,idealNormalGivenAutomorphism_representation]
  exact ⟨idealNormalGivenDivided_unique A I σ l t F1 _ D _ F hc hact hr,
    idealNormalGivenFrobenius_unique A I σ l t F1 _ D _ F hc hact e he hr⟩

end VasiuICM

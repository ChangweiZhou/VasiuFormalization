import RequestProject.Reuse.IdealNormalGeneration
import RequestProject.Reuse.IdealNormalQuotientAction

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (I : Ideal A) (σ : A →+* A)
  (F1 : I →ₛₗ[σ] A) (θ : A) (l t : Type*)
local notation "P" => ((l → A) × (t → A))
local notation "Q" => LinearMap.range (idealNormalInclusion A I l t)

def idealNormalCoordinateEquiv : ((l → A) × (t → I)) ≃ₗ[A] Q :=
  LinearEquiv.ofInjective _ (idealNormalInclusion_injective A I l t)

def idealNormalSubmoduleScalarElement (a : I) (v : P) : Q :=
  ⟨(a : A) • v, idealNormalScalarElement A I l t a v,idealNormalScalarElement_inclusion A I l t a v⟩

theorem idealNormalCoordinateEquiv_scalar (a : I) (v : P) :
    idealNormalCoordinateEquiv A I l t (idealNormalScalarElement A I l t a v) =
      idealNormalSubmoduleScalarElement A I l t a v := by
  apply Subtype.ext
  exact idealNormalScalarElement_inclusion A I l t a v

def idealNormalSubmoduleDivided (U : P ≃ₗ[A] P) : Q →ₛₗ[σ] P :=
  (idealNormalDivided A I σ F1 l t U).comp (idealNormalCoordinateEquiv A I l t).symm.toLinearMap

theorem idealNormalSubmoduleDivided_coordinate (U : P ≃ₗ[A] P) (v : (l → A) × (t → I)) :
    idealNormalSubmoduleDivided A I σ F1 l t U (idealNormalCoordinateEquiv A I l t v) =
      idealNormalDivided A I σ F1 l t U v := by
  change idealNormalDivided A I σ F1 l t U ((idealNormalCoordinateEquiv A I l t).symm ((idealNormalCoordinateEquiv A I l t) v)) = _
  rw [LinearEquiv.symm_apply_apply]

theorem idealNormalSubmoduleDivided_ideal_action
    (hθ : ∀ a : I, σ (a : A) = θ * F1 a) (U : P ≃ₗ[A] P) (a : I) (v : P) :
    idealNormalSubmoduleDivided A I σ F1 l t U (idealNormalSubmoduleScalarElement A I l t a v) =
      F1 a • idealNormalFrobenius A σ θ l t U v := by
  rw [← idealNormalCoordinateEquiv_scalar,idealNormalSubmoduleDivided_coordinate]
  exact idealNormalOperators_ideal_action A I σ F1 θ l t hθ U a v

theorem idealNormalSubmoduleDivided_span [Fintype l] [Fintype t]
    (e : I) (he : F1 e = 1) (U : P ≃ₗ[A] P) :
    Submodule.span A (Set.range (idealNormalSubmoduleDivided A I σ F1 l t U)) = ⊤ := by
  have hr : Set.range (idealNormalSubmoduleDivided A I σ F1 l t U) =
      Set.range (idealNormalDivided A I σ F1 l t U) := by
    ext v
    constructor
    · rintro ⟨q,rfl⟩
      exact ⟨(idealNormalCoordinateEquiv A I l t).symm q,rfl⟩
    · rintro ⟨q,rfl⟩
      exact ⟨idealNormalCoordinateEquiv A I l t q,idealNormalSubmoduleDivided_coordinate A I σ F1 l t U q⟩
  rw [hr]
  exact idealNormalDivided_span_range A I σ F1 l t e he U

end VasiuICM

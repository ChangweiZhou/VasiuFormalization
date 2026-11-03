import RequestProject.Reuse.IdealNormalSubmoduleOperators
import RequestProject.Reuse.FrobeniusLinearizationBasis

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (σ : A →+* A) (l t : Type*) [Fintype l] [Fintype t]
local notation "P" => ((l → A) × (t → A))

def idealNormalRepresentation (U : P ≃ₗ[A] P) : P →ₛₗ[σ] P :=
  idealNormalFrobenius A σ 1 l t U

theorem idealNormalRepresentation_span (U : P ≃ₗ[A] P) :
    Submodule.span A (Set.range (idealNormalRepresentation A σ l t U)) = ⊤ := by
  classical
  let b := (Pi.basisFun A l).prod (Pi.basisFun A t)
  let c := b.map U
  apply top_unique
  rw [← c.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  apply Submodule.subset_span
  refine ⟨b i, ?_⟩
  change U _ = U _
  apply congrArg U
  cases i with
  | inl i =>
      apply Prod.ext <;> funext j
      · by_cases h : j=i
        · subst j; simp [idealNormalFrobeniusCoordinates,b,Pi.basisFun_apply]
        · simp [idealNormalFrobeniusCoordinates,b,Pi.basisFun_apply,h,Ne.symm h]
      · simp [idealNormalFrobeniusCoordinates,b]
  | inr i =>
      apply Prod.ext <;> funext j
      · simp [idealNormalFrobeniusCoordinates,b]
      · by_cases h : j=i
        · subst j; simp [idealNormalFrobeniusCoordinates,b,Pi.basisFun_apply]
        · simp [idealNormalFrobeniusCoordinates,b,Pi.basisFun_apply,h,Ne.symm h]

def idealNormalRepresentationLinearization (U : P ≃ₗ[A] P) :
    letI := ringHomTensorAddCommGroup A A σ P
    letI := ringHomTensorTargetModule A A σ P
    ringHomTensorCarrier A A σ P ≃ₗ[A] P :=
  ringHomTensorLinearizationEquiv A σ P ((Pi.basisFun A l).prod (Pi.basisFun A t))
    (idealNormalRepresentation A σ l t U) (idealNormalRepresentation_span A σ l t U)

theorem idealNormalRepresentationLinearization_tmul (U : P ≃ₗ[A] P) (a : A) (v : P) :
    idealNormalRepresentationLinearization A σ l t U (ringHomTensorTmul A A σ P a v) =
      a • idealNormalRepresentation A σ l t U v := rfl

end VasiuICM

import RequestProject.Reuse.IdealNormalGivenRepresentationSpan
import RequestProject.Reuse.FrobeniusLinearizationBasis

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (I : Ideal A) (σ : A →+* A) (l t : Type*) [Fintype l] [Fintype t]
local notation "P" => ((l → A) × (t → A))
local notation "Q" => LinearMap.range (idealNormalInclusion A I l t)
variable (F1 : I →ₛₗ[σ] A) (D : (LinearMap.range (idealNormalInclusion A I l t)) →ₛₗ[σ] ((l → A) × (t → A))) (F : ((l → A) × (t → A)) →ₛₗ[σ] ((l → A) × (t → A)))
  (hact : ∀ (a : I) (v : ((l → A) × (t → A))), D (idealNormalSubmoduleScalarElement A I l t a v) = F1 a • F v)
  (hD : Submodule.span A (Set.range D) = ⊤)

def idealNormalGivenLinearization :
    letI := ringHomTensorAddCommGroup A A σ P
    letI := ringHomTensorTargetModule A A σ P
    ringHomTensorCarrier A A σ P ≃ₗ[A] P :=
  ringHomTensorLinearizationEquiv A σ P ((Pi.basisFun A l).prod (Pi.basisFun A t))
    (idealNormalGivenRepresentation A I σ l t D F)
    (idealNormalGivenRepresentation_span A I σ l t F1 D F hact hD)

theorem idealNormalGivenLinearization_tmul (a : A) (v : P) :
    idealNormalGivenLinearization A I σ l t F1 D F hact hD (ringHomTensorTmul A A σ P a v) =
      a • idealNormalGivenRepresentation A I σ l t D F v := rfl

def idealNormalGivenAutomorphism : P ≃ₗ[A] P := by
  letI := ringHomTensorAddCommGroup A A σ P
  letI := ringHomTensorTargetModule A A σ P
  exact (ringHomTensorBasisEquiv A σ P ((Pi.basisFun A l).prod (Pi.basisFun A t))).symm.trans
    (idealNormalGivenLinearization A I σ l t F1 D F hact hD)

theorem idealNormalGivenAutomorphism_basis (i : l ⊕ t) :
    idealNormalGivenAutomorphism A I σ l t F1 D F hact hD
      (((Pi.basisFun A l).prod (Pi.basisFun A t)) i) =
    idealNormalGivenRepresentation A I σ l t D F
      (((Pi.basisFun A l).prod (Pi.basisFun A t)) i) := by
  letI := ringHomTensorAddCommGroup A A σ P
  letI := ringHomTensorTargetModule A A σ P
  have hb := ringHomTensorBasisEquiv_basis A σ P ((Pi.basisFun A l).prod (Pi.basisFun A t)) i
  change idealNormalGivenLinearization A I σ l t F1 D F hact hD
    ((ringHomTensorBasisEquiv A σ P ((Pi.basisFun A l).prod (Pi.basisFun A t))).symm _) = _
  rw [← hb, LinearEquiv.symm_apply_apply, idealNormalGivenLinearization_tmul, one_smul, hb]

end VasiuICM

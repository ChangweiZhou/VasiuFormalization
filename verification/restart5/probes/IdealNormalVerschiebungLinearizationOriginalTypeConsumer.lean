import RequestProject.Reuse.IdealNormalVerschiebungLinearization
set_option pp.universes true
noncomputable section
namespace VasiuICM
universe uA ul ut
variable (A : Type uA) [CommRing A] (σ : A →+* A)
  (l : Type ul) (t : Type ut) [Fintype l] [Fintype t]
local notation "P" => ((l → A) × (t → A))

def consume_idealNormalRightScale (θ : A) : P →ₗ[A] P := idealNormalRightScale A l t θ

def consume_idealNormalLeftScale (θ : A) : P →ₗ[A] P := idealNormalLeftScale A l t θ

def consume_idealNormalTwistedCoordinates :
    letI := ringHomTensorAddCommGroup A A σ P
    letI := ringHomTensorTargetModule A A σ P
    ringHomTensorCarrier A A σ P ≃ₗ[A] P := idealNormalTwistedCoordinates A σ l t

def consume_idealNormalTwistedCoordinates_tmul (a : A) (v : P) :
    idealNormalTwistedCoordinates A σ l t (ringHomTensorTmul A A σ P a v) =
      a • (fun i => σ (v.1 i), fun j => σ (v.2 j)) := idealNormalTwistedCoordinates_tmul A σ l t a v

def consume_idealNormalVerschiebungLinearization (θ : A) (U : P ≃ₗ[A] P) :
    letI := ringHomTensorAddCommGroup A A σ P
    letI := ringHomTensorTargetModule A A σ P
    P →ₗ[A] ringHomTensorCarrier A A σ P := idealNormalVerschiebungLinearization A σ l t θ U

def consume_idealNormalVerschiebungLinearization_normal (θ : A) (U : P ≃ₗ[A] P) (v : P) :
    letI := ringHomTensorAddCommGroup A A σ P
    letI := ringHomTensorTargetModule A A σ P
    idealNormalVerschiebungLinearization A σ l t θ U (U v) =
      (idealNormalTwistedCoordinates A σ l t).symm (v.1, θ • v.2) := idealNormalVerschiebungLinearization_normal A σ l t θ U v

def consume_idealNormalVerschiebungLinearization_frobenius (θ : A) (U : P ≃ₗ[A] P) (a : A) (v : P) :
    letI := ringHomTensorAddCommGroup A A σ P
    letI := ringHomTensorTargetModule A A σ P
    idealNormalVerschiebungLinearization A σ l t θ U
      (a • idealNormalFrobenius A σ θ l t U v) =
        θ • ringHomTensorTmul A A σ P a v := idealNormalVerschiebungLinearization_frobenius A σ l t θ U a v

def consume_idealNormalFrobeniusLinearization_coordinates (θ : A) (U : P ≃ₗ[A] P) :
    letI := ringHomTensorAddCommGroup A A σ P
    letI := ringHomTensorTargetModule A A σ P
    ∀ z : ringHomTensorCarrier A A σ P,
      ringHomTensorLinearization A A σ P P (idealNormalFrobenius A σ θ l t U) z =
        U (idealNormalLeftScale A l t θ (idealNormalTwistedCoordinates A σ l t z)) := idealNormalFrobeniusLinearization_coordinates A σ l t θ U

def consume_idealNormalFrobeniusLinearization_comp_verschiebung (θ : A) (U : P ≃ₗ[A] P) (x : P) :
    ringHomTensorLinearization A A σ P P (idealNormalFrobenius A σ θ l t U)
      (idealNormalVerschiebungLinearization A σ l t θ U x) = θ • x := idealNormalFrobeniusLinearization_comp_verschiebung A σ l t θ U x

def consume_idealNormalVerschiebungLinearization_comp_frobenius (θ : A) (U : P ≃ₗ[A] P) :
    letI := ringHomTensorAddCommGroup A A σ P
    letI := ringHomTensorTargetModule A A σ P
    ∀ z : ringHomTensorCarrier A A σ P,
      idealNormalVerschiebungLinearization A σ l t θ U
        (ringHomTensorLinearization A A σ P P (idealNormalFrobenius A σ θ l t U) z) = θ • z := idealNormalVerschiebungLinearization_comp_frobenius A σ l t θ U

variable (I : Ideal A) (F1 : I →ₛₗ[σ] A)
def consume_idealNormalVerschiebungLinearization_divided (θ : A)
    (hθ : ∀ a : I, σ (a : A) = θ * F1 a)
    (U : P ≃ₗ[A] P) (a : A) (v : (l → A) × (t → I)) :
    letI := ringHomTensorAddCommGroup A A σ P
    letI := ringHomTensorTargetModule A A σ P
    idealNormalVerschiebungLinearization A σ l t θ U
      (a • idealNormalDivided A I σ F1 l t U v) =
        ringHomTensorTmul A A σ P a (idealNormalInclusion A I l t v) := idealNormalVerschiebungLinearization_divided A σ l t I F1 θ hθ U a v

end VasiuICM

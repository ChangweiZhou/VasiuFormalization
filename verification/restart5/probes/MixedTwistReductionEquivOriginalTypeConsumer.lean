import RequestProject.Reuse.MixedTwistReductionEquiv
set_option pp.universes true
noncomputable section
namespace VasiuICM
universe uR uS uA uP
variable (R : Type uR) (S : Type uS) (A : Type uA)
  [CommRing R] [CommRing S] [CommRing A]
  (f : R →+* S) (σ : R →+* R) (τ : S →+* S)
  (hcomm : f.comp σ = τ.comp f) (c : S →+* A)
  (P : Type uP) [AddCommGroup P] [Module R P]
def consume_mixedTwistReductionEquiv :
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorTargetModule R S f P
  letI := ringHomTensorAddCommGroup R A ((c.comp f).comp σ) P
  letI := ringHomTensorTargetModule R A ((c.comp f).comp σ) P
  letI := ringHomTensorAddCommGroup R A ((c.comp τ).comp f) P
  letI := ringHomTensorTargetModule R A ((c.comp τ).comp f) P
  letI := ringHomTensorAddCommGroup S A (c.comp τ) (ringHomTensorCarrier R S f P)
  letI := ringHomTensorTargetModule S A (c.comp τ) (ringHomTensorCarrier R S f P)
  (ringHomTensorCarrier R A ((c.comp f).comp σ) P) ≃ₗ[A] (ringHomTensorCarrier S A (c.comp τ) (ringHomTensorCarrier R S f P)) := by
  exact mixedTwistReductionEquiv R S A f σ τ hcomm c P

def consume_mixedTwistReductionEquiv_tmul :
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorTargetModule R S f P
  letI := ringHomTensorAddCommGroup R A ((c.comp f).comp σ) P
  letI := ringHomTensorTargetModule R A ((c.comp f).comp σ) P
  letI := ringHomTensorAddCommGroup R A ((c.comp τ).comp f) P
  letI := ringHomTensorTargetModule R A ((c.comp τ).comp f) P
  letI := ringHomTensorAddCommGroup S A (c.comp τ) (ringHomTensorCarrier R S f P)
  letI := ringHomTensorTargetModule S A (c.comp τ) (ringHomTensorCarrier R S f P)
  ∀ (a : A) (x : P), mixedTwistReductionEquiv R S A f σ τ hcomm c P (ringHomTensorTmul R A ((c.comp f).comp σ) P a x) =
    ringHomTensorTmul S A (c.comp τ) (ringHomTensorCarrier R S f P) a (ringHomTensorTmul R S f P 1 x) := by
  exact mixedTwistReductionEquiv_tmul R S A f σ τ hcomm c P

def reconstruct_mixedTwistReductionEquiv :
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorTargetModule R S f P
  letI := ringHomTensorAddCommGroup R A ((c.comp f).comp σ) P
  letI := ringHomTensorTargetModule R A ((c.comp f).comp σ) P
  letI := ringHomTensorAddCommGroup R A ((c.comp τ).comp f) P
  letI := ringHomTensorTargetModule R A ((c.comp τ).comp f) P
  letI := ringHomTensorAddCommGroup S A (c.comp τ) (ringHomTensorCarrier R S f P)
  letI := ringHomTensorTargetModule S A (c.comp τ) (ringHomTensorCarrier R S f P)
  (ringHomTensorCarrier R A ((c.comp f).comp σ) P) ≃ₗ[A] (ringHomTensorCarrier S A (c.comp τ) (ringHomTensorCarrier R S f P)) := by
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorTargetModule R S f P
  letI := ringHomTensorAddCommGroup R A ((c.comp f).comp σ) P
  letI := ringHomTensorTargetModule R A ((c.comp f).comp σ) P
  letI := ringHomTensorAddCommGroup R A ((c.comp τ).comp f) P
  letI := ringHomTensorTargetModule R A ((c.comp τ).comp f) P
  letI := ringHomTensorAddCommGroup S A (c.comp τ) (ringHomTensorCarrier R S f P)
  letI := ringHomTensorTargetModule S A (c.comp τ) (ringHomTensorCarrier R S f P)
  exact {
    toFun := mixedTwistReductionEquiv R S A f σ τ hcomm c P
    invFun := (mixedTwistReductionEquiv R S A f σ τ hcomm c P).symm
    left_inv := (mixedTwistReductionEquiv R S A f σ τ hcomm c P).left_inv
    right_inv := (mixedTwistReductionEquiv R S A f σ τ hcomm c P).right_inv
    map_add' := (mixedTwistReductionEquiv R S A f σ τ hcomm c P).map_add
    map_smul' := (mixedTwistReductionEquiv R S A f σ τ hcomm c P).map_smul }
end VasiuICM

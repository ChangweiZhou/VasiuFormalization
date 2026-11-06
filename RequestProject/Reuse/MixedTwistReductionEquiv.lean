import RequestProject.Reuse.RingHomTensorCoefficientCongr
import RequestProject.Reuse.RingHomTensorFlatten
noncomputable section
namespace VasiuICM
universe uR uS uA uP
variable (R : Type uR) (S : Type uS) (A : Type uA)
  [CommRing R] [CommRing S] [CommRing A]
  (f : R →+* S) (σ : R →+* R) (τ : S →+* S)
  (hcomm : f.comp σ = τ.comp f) (c : S →+* A)
  (P : Type uP) [AddCommGroup P] [Module R P]
def mixedTwistReductionEquiv :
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
  have hc : ((c.comp f).comp σ) = ((c.comp τ).comp f) := by
    apply RingHom.ext
    intro r
    exact congrArg c (congrArg (fun g : R →+* S => g r) hcomm)
  exact (ringHomTensorCoefficientCongr R A ((c.comp f).comp σ) ((c.comp τ).comp f) hc P).trans
    (ringHomTensorFlatten R S A f (c.comp τ) P).symm

theorem mixedTwistReductionEquiv_tmul :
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
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorTargetModule R S f P
  letI := ringHomTensorAddCommGroup R A ((c.comp f).comp σ) P
  letI := ringHomTensorTargetModule R A ((c.comp f).comp σ) P
  letI := ringHomTensorAddCommGroup R A ((c.comp τ).comp f) P
  letI := ringHomTensorTargetModule R A ((c.comp τ).comp f) P
  letI := ringHomTensorAddCommGroup S A (c.comp τ) (ringHomTensorCarrier R S f P)
  letI := ringHomTensorTargetModule S A (c.comp τ) (ringHomTensorCarrier R S f P)
  intro a x
  unfold mixedTwistReductionEquiv
  rw [LinearEquiv.trans_apply, ringHomTensorCoefficientCongr_tmul,
    ringHomTensorFlatten_symm_tmul]

end VasiuICM
set_option pp.universes true
#check @VasiuICM.mixedTwistReductionEquiv
#print axioms VasiuICM.mixedTwistReductionEquiv
#check @VasiuICM.mixedTwistReductionEquiv_tmul
#print axioms VasiuICM.mixedTwistReductionEquiv_tmul

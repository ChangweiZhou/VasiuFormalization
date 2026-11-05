import RequestProject.Reuse.RingHomTensorLinearEquiv
noncomputable section
namespace VasiuICM
namespace RingHomTensorLinearEquivOriginalConsumer
universe uR uS uM uN
variable (R : Type uR) (S : Type uS) [CommRing R] [CommRing S] (f : R →+* S)
  (M : Type uM) (N : Type uN) [AddCommGroup M] [AddCommGroup N]
  [Module R M] [Module R N] (e : M ≃ₗ[R] N)

def ringHomTensorLinearEquiv_originalType :
    letI := ringHomTensorAddCommGroup R S f M
    letI := ringHomTensorAddCommGroup R S f N
    letI := ringHomTensorTargetModule R S f M
    letI := ringHomTensorTargetModule R S f N
    ringHomTensorCarrier R S f M ≃ₗ[S] ringHomTensorCarrier R S f N := by
  exact VasiuICM.ringHomTensorLinearEquiv R S f M N e

theorem ringHomTensorLinearEquiv_tmul_originalType (s : S) (x : M) :
    ringHomTensorLinearEquiv R S f M N e (ringHomTensorTmul R S f M s x) =
      ringHomTensorTmul R S f N s (e x) := by
  exact VasiuICM.ringHomTensorLinearEquiv_tmul R S f M N e s x
end RingHomTensorLinearEquivOriginalConsumer
end VasiuICM

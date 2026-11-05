import RequestProject.Reuse.RingHomTensorIdentityEquiv
noncomputable section
namespace RingHomTensorIdentityEquivOriginalConsumer
open VasiuICM
variable (R : Type*) [CommRing R] (h : R →+* R) (hh : h = RingHom.id R)
  (P : Type*) [AddCommGroup P] [Module R P]

def consume_ringHomTensorIdentityEquiv :
    letI := ringHomTensorAddCommGroup R R h P;
    letI := ringHomTensorTargetModule R R h P;
    ringHomTensorCarrier R R h P ≃ₗ[R] P := by
  exact VasiuICM.ringHomTensorIdentityEquiv R h hh P

theorem consume_ringHomTensorIdentityEquiv_tmul (r : R) (x : P) :
    ringHomTensorIdentityEquiv R h hh P (ringHomTensorTmul R R h P r x) = r • x := by
  exact VasiuICM.ringHomTensorIdentityEquiv_tmul R h hh P r x

theorem consume_ringHomTensorIdentityEquiv_injective :
    Function.Injective (ringHomTensorIdentityEquiv R h hh P) := by
  exact VasiuICM.ringHomTensorIdentityEquiv_injective R h hh P

end RingHomTensorIdentityEquivOriginalConsumer

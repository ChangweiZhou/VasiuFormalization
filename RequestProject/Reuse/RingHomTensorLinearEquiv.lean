import RequestProject.Reuse.RingHomScalarExtensionData
import Mathlib.LinearAlgebra.TensorProduct.Tower
noncomputable section
namespace VasiuICM
universe uR uS uM uN
variable (R : Type uR) (S : Type uS) [CommRing R] [CommRing S] (f : R →+* S)
  (M : Type uM) (N : Type uN) [AddCommGroup M] [AddCommGroup N]
  [Module R M] [Module R N] (e : M ≃ₗ[R] N)
/-- Base change of an actual linear equivalence with the native target-ring scalar action. -/
def ringHomTensorLinearEquiv :
    letI := ringHomTensorAddCommGroup R S f M
    letI := ringHomTensorAddCommGroup R S f N
    letI := ringHomTensorTargetModule R S f M
    letI := ringHomTensorTargetModule R S f N
    ringHomTensorCarrier R S f M ≃ₗ[S] ringHomTensorCarrier R S f N := by
  letI := f.toAlgebra
  exact TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl S S) e

theorem ringHomTensorLinearEquiv_tmul (s : S) (x : M) :
    ringHomTensorLinearEquiv R S f M N e (ringHomTensorTmul R S f M s x) =
      ringHomTensorTmul R S f N s (e x) := by
  letI := f.toAlgebra
  exact TensorProduct.AlgebraTensorModule.congr_tmul (LinearEquiv.refl S S) e s x
end VasiuICM

import RequestProject.Reuse.RingHomScalarExtensionData
import Mathlib.LinearAlgebra.TensorProduct.Associator

noncomputable section
namespace VasiuICM
variable (R : Type*) [CommRing R] (h : R →+* R) (hh : h = RingHom.id R)
  (P : Type*) [AddCommGroup P] [Module R P]

/-- Identity scalar extension, retaining the carrier's canonical target-ring action. -/
def ringHomTensorIdentityEquiv :
    letI := ringHomTensorAddCommGroup R R h P;
    letI := ringHomTensorTargetModule R R h P;
    ringHomTensorCarrier R R h P ≃ₗ[R] P := by
  subst h
  exact TensorProduct.lid R P

/-- Literal tensor readback for identity scalar extension. -/
theorem ringHomTensorIdentityEquiv_tmul (r : R) (x : P) :
    ringHomTensorIdentityEquiv R h hh P (ringHomTensorTmul R R h P r x) = r • x := by
  subst h
  rfl

theorem ringHomTensorIdentityEquiv_injective :
    Function.Injective (ringHomTensorIdentityEquiv R h hh P) := by
  letI := ringHomTensorAddCommGroup R R h P
  letI := ringHomTensorTargetModule R R h P
  exact (ringHomTensorIdentityEquiv R h hh P).injective
end VasiuICM

import RequestProject.Reuse.ScalarExtensionLinearizationRange
import Mathlib.LinearAlgebra.TensorProduct.Basis

noncomputable section
namespace VasiuICM
variable (R S : Type*) [CommRing R] [CommRing S] (f : R →+* S)
  (M N : Type*) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
  {ι : Type*} (b : Module.Basis ι R M) (c : Module.Basis ι S N)

def ringHomTensorBasesEquiv :
    letI := ringHomTensorAddCommGroup R S f M
    letI := ringHomTensorTargetModule R S f M
    ringHomTensorCarrier R S f M ≃ₗ[S] N := by
  letI := f.toAlgebra
  exact (b.baseChange S).equiv c (Equiv.refl ι)

theorem ringHomTensorBasesEquiv_basis (i : ι) :
    ringHomTensorBasesEquiv R S f M N b c (ringHomTensorTmul R S f M 1 (b i)) = c i := by
  letI := f.toAlgebra
  change (b.baseChange S).equiv c (Equiv.refl ι) ((1:S) ⊗ₜ[R] b i) = c i
  rw [← Module.Basis.baseChange_apply, Module.Basis.equiv_apply]
  rfl

end VasiuICM

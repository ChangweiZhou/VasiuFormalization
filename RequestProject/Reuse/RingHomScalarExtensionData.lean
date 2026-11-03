import RequestProject.Reuse.CanonicalScalarExtensionAction
import RequestProject.Reuse.ScalarExtensionAnnihilators

noncomputable section
namespace VasiuICM
open TensorProduct
variable (R S : Type*) [CommRing R] [CommRing S] (f : R →+* S)
variable (M : Type*) [AddCommGroup M] [Module R M]

/-- Literal scalar-extension tensor with its source ring-hom action fixed. -/
def ringHomTensorCarrier : Type _ :=
  letI := f.toAlgebra
  S ⊗[R] M

def ringHomTensorAddCommGroup : AddCommGroup (ringHomTensorCarrier R S f M) :=
  letI := f.toAlgebra
  inferInstanceAs (AddCommGroup (S ⊗[R] M))

def ringHomTensorTargetModule :
    letI := ringHomTensorAddCommGroup R S f M
    Module S (ringHomTensorCarrier R S f M) :=
  letI := f.toAlgebra
  scalarExtensionTargetModule R S M

def ringHomTensorTmul (s : S) (m : M) : ringHomTensorCarrier R S f M :=
  letI := f.toAlgebra
  s ⊗ₜ[R] m

theorem ringHomTensorTarget_smul (s t : S) (m : M) :
    @SMul.smul S (ringHomTensorCarrier R S f M)
      (ringHomTensorTargetModule R S f M).toSMul s (ringHomTensorTmul R S f M t m) =
      ringHomTensorTmul R S f M (s * t) m := rfl

theorem ringHomTensor_balance (r : R) (s : S) (m : M) :
    ringHomTensorTmul R S f M (f r * s) m = ringHomTensorTmul R S f M s (r • m) := by
  letI := f.toAlgebra
  exact scalarExtensionTarget_balance R S M r s m

variable (N : Type*) [AddCommGroup N] [Module R N]
def ringHomTensorMap (φ : M →ₗ[R] N) :
    letI := ringHomTensorAddCommGroup R S f M
    letI := ringHomTensorAddCommGroup R S f N
    letI := ringHomTensorTargetModule R S f M
    letI := ringHomTensorTargetModule R S f N
    ringHomTensorCarrier R S f M →ₗ[S] ringHomTensorCarrier R S f N :=
  letI := f.toAlgebra
  φ.baseChange S

theorem ringHomTensorMap_tmul (φ : M →ₗ[R] N) (s : S) (m : M) :
    ringHomTensorMap R S f M N φ (ringHomTensorTmul R S f M s m) =
      ringHomTensorTmul R S f N s (φ m) := rfl
end VasiuICM
#print axioms VasiuICM.ringHomTensorCarrier
#print axioms VasiuICM.ringHomTensorTargetModule
#print axioms VasiuICM.ringHomTensorTarget_smul
#print axioms VasiuICM.ringHomTensor_balance
#print axioms VasiuICM.ringHomTensorMap
#print axioms VasiuICM.ringHomTensorMap_tmul

import RequestProject.Reuse.RingHomScalarExtensionData
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.TensorProduct.Projective
noncomputable section
namespace VasiuICM
open TensorProduct
universe uR uS uM
variable (R : Type uR) (S : Type uS) [CommRing R] [CommRing S]
  (f : R →+* S) (M : Type uM) [AddCommGroup M] [Module R M]
theorem ringHomTensor_finite [Module.Finite R M] :
    letI := ringHomTensorAddCommGroup R S f M
    letI := ringHomTensorTargetModule R S f M
    Module.Finite S (ringHomTensorCarrier R S f M) := by
  letI := ringHomTensorAddCommGroup R S f M
  letI := ringHomTensorTargetModule R S f M
  letI := f.toAlgebra
  change Module.Finite S (S ⊗[R] M)
  infer_instance

theorem ringHomTensor_projective [Module.Projective R M] :
    letI := ringHomTensorAddCommGroup R S f M
    letI := ringHomTensorTargetModule R S f M
    Module.Projective S (ringHomTensorCarrier R S f M) := by
  letI := ringHomTensorAddCommGroup R S f M
  letI := ringHomTensorTargetModule R S f M
  letI := f.toAlgebra
  change Module.Projective S (S ⊗[R] M)
  infer_instance

end VasiuICM
set_option pp.universes true
#check @VasiuICM.ringHomTensor_finite
#print axioms VasiuICM.ringHomTensor_finite
#check @VasiuICM.ringHomTensor_projective
#print axioms VasiuICM.ringHomTensor_projective

import RequestProject.Reuse.RingHomTensorFiniteProjective
set_option pp.universes true
noncomputable section
namespace VasiuICM
open TensorProduct
universe uR uS uM
variable (R : Type uR) (S : Type uS) [CommRing R] [CommRing S]
  (f : R →+* S) (M : Type uM) [AddCommGroup M] [Module R M]
def consume_ringHomTensor_finite [Module.Finite R M] :
    letI := ringHomTensorAddCommGroup R S f M
    letI := ringHomTensorTargetModule R S f M
    Module.Finite S (ringHomTensorCarrier R S f M) := ringHomTensor_finite R S f M

def consume_ringHomTensor_projective [Module.Projective R M] :
    letI := ringHomTensorAddCommGroup R S f M
    letI := ringHomTensorTargetModule R S f M
    Module.Projective S (ringHomTensorCarrier R S f M) := ringHomTensor_projective R S f M

end VasiuICM

import RequestProject.Reuse.RingHomTensorIdealTransport
set_option pp.universes true
noncomputable section
namespace VasiuICM
universe uR uS uP
variable (R : Type uR) (S : Type uS) [CommRing R] [CommRing S]
  (f : R →+* S) (P : Type uP) [AddCommGroup P] [Module R P]
  (I : Ideal R) (J : Ideal S) (hIJ : I ≤ Ideal.comap f J)
include hIJ
def consume_ringHomTensorTmul_mem_ideal_of_mem (a : S) (u : P) (hu : u ∈ I • (⊤ : Submodule R P)) :
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorTargetModule R S f P
  ringHomTensorTmul R S f P a u ∈ J • (⊤ : Submodule S (ringHomTensorCarrier R S f P)) := ringHomTensorTmul_mem_ideal_of_mem R S f P I J hIJ a u hu
end VasiuICM

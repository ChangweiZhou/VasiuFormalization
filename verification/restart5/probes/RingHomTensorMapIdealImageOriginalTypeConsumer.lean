import RequestProject.Reuse.RingHomTensorMapIdealImage
set_option pp.universes true
noncomputable section
namespace VasiuICM
universe uR uS uP uM
variable (R : Type uR) (S : Type uS) [CommRing R] [CommRing S]
  (σ : R →+* S) (P : Type uP) (M : Type uM)
  [AddCommGroup P] [Module R P] [AddCommGroup M] [Module R M]
  (I : Ideal R) (J : Ideal S) (hIJ : I ≤ Ideal.comap σ J)
include hIJ
def consume_ringHomTensorMap_range_le_ideal (f : P →ₗ[R] M) (hf : LinearMap.range f ≤ I • (⊤ : Submodule R M)) :
  letI := ringHomTensorAddCommGroup R S σ P
  letI := ringHomTensorTargetModule R S σ P
  letI := ringHomTensorAddCommGroup R S σ M
  letI := ringHomTensorTargetModule R S σ M
  LinearMap.range (ringHomTensorMap R S σ P M f) ≤
    J • (⊤ : Submodule S (ringHomTensorCarrier R S σ M)) := ringHomTensorMap_range_le_ideal R S σ P M I J hIJ f hf
end VasiuICM

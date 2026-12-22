import RequestProject.Reuse.RingHomScalarExtensionData
import RequestProject.Reuse.TensorIdealRange
noncomputable section
namespace VasiuICM
universe uR uS uP
variable (R : Type uR) (S : Type uS) [CommRing R] [CommRing S]
  (f : R →+* S) (P : Type uP) [AddCommGroup P] [Module R P]
  (I : Ideal R) (J : Ideal S) (hIJ : I ≤ Ideal.comap f J)
include hIJ
theorem ringHomTensorTmul_mem_ideal_of_mem (a : S) (u : P) (hu : u ∈ I • (⊤ : Submodule R P)) :
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorTargetModule R S f P
  ringHomTensorTmul R S f P a u ∈ J • (⊤ : Submodule S (ringHomTensorCarrier R S f P)) := by
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorTargetModule R S f P
  refine Submodule.smul_induction_on hu ?_ ?_
  · intro r hr y _
    rw [← ringHomTensor_balance]
    have h : (f r) • ringHomTensorTmul R S f P a y ∈
        J • (⊤ : Submodule S (ringHomTensorCarrier R S f P)) :=
      Submodule.smul_mem_smul (hIJ hr) Submodule.mem_top
    simpa only [ringHomTensorTarget_smul] using! h
  · intro x y hx hy
    simpa only [ringHomTensorTmul, TensorProduct.tmul_add] using!
      Submodule.add_mem (J • (⊤ : Submodule S (ringHomTensorCarrier R S f P))) hx hy
end VasiuICM
set_option pp.universes true
#check @VasiuICM.ringHomTensorTmul_mem_ideal_of_mem
#print axioms VasiuICM.ringHomTensorTmul_mem_ideal_of_mem

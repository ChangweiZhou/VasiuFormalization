import RequestProject.Reuse.RingHomTensorIdealTransport
noncomputable section
namespace VasiuICM
universe uR uS uP uM
variable (R : Type uR) (S : Type uS) [CommRing R] [CommRing S]
  (σ : R →+* S) (P : Type uP) (M : Type uM)
  [AddCommGroup P] [Module R P] [AddCommGroup M] [Module R M]
  (I : Ideal R) (J : Ideal S) (hIJ : I ≤ Ideal.comap σ J)
include hIJ
theorem ringHomTensorMap_range_le_ideal (f : P →ₗ[R] M) (hf : LinearMap.range f ≤ I • (⊤ : Submodule R M)) :
  letI := ringHomTensorAddCommGroup R S σ P
  letI := ringHomTensorTargetModule R S σ P
  letI := ringHomTensorAddCommGroup R S σ M
  letI := ringHomTensorTargetModule R S σ M
  LinearMap.range (ringHomTensorMap R S σ P M f) ≤
    J • (⊤ : Submodule S (ringHomTensorCarrier R S σ M)) := by
  letI := ringHomTensorAddCommGroup R S σ P
  letI := ringHomTensorTargetModule R S σ P
  letI := ringHomTensorAddCommGroup R S σ M
  letI := ringHomTensorTargetModule R S σ M
  rintro _ ⟨z, rfl⟩
  letI := σ.toAlgebra
  induction z using TensorProduct.induction_on with
  | zero => simpa only [map_zero] using! (J • (⊤ : Submodule S (ringHomTensorCarrier R S σ M))).zero_mem
  | add z w hz hw => simpa only [map_add] using! (J • (⊤ : Submodule S (ringHomTensorCarrier R S σ M))).add_mem hz hw
  | tmul a x =>
      change (ringHomTensorMap R S σ P M f) (ringHomTensorTmul R S σ P a x) ∈ _
      rw [ringHomTensorMap_tmul]
      exact ringHomTensorTmul_mem_ideal_of_mem R S σ M I J hIJ a (f x) (hf (LinearMap.mem_range_self f x))
end VasiuICM
set_option pp.universes true
#check @VasiuICM.ringHomTensorMap_range_le_ideal
#print axioms VasiuICM.ringHomTensorMap_range_le_ideal

import RequestProject.Reuse.RingHomScalarExtensionData
import RequestProject.Reuse.TensorSurjectiveReductionKernel
noncomputable section
namespace VasiuICM
universe uR uS uA uP
variable (R : Type uR) (S : Type uS) (A : Type uA)
  [CommRing R] [CommRing S] [CommRing A]
  (f : R →+* S) (c : S →+* A)
  (P : Type uP) [AddCommGroup P] [Module R P]
def ringHomTensorCoefficientReduction :
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorTargetModule R S f P
  letI := ringHomTensorAddCommGroup R A (c.comp f) P
  letI := ringHomTensorTargetModule R A (c.comp f) P
  (ringHomTensorCarrier R S f P) →ₛₗ[c] (ringHomTensorCarrier R A (c.comp f) P) := by
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorTargetModule R S f P
  letI := ringHomTensorAddCommGroup R A (c.comp f) P
  letI := ringHomTensorTargetModule R A (c.comp f) P
  letI := f.toAlgebra
  letI := (c.comp f).toAlgebra
  let ca : S →ₐ[R] A := { c with commutes' := fun _ => rfl }
  exact tensorSurjectiveReduction R S A ca P P (LinearMap.id)

theorem ringHomTensorCoefficientReduction_tmul :
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorTargetModule R S f P
  letI := ringHomTensorAddCommGroup R A (c.comp f) P
  letI := ringHomTensorTargetModule R A (c.comp f) P
  ∀ (s : S) (x : P), (ringHomTensorCoefficientReduction R S A f c P) (ringHomTensorTmul R S f P s x) = ringHomTensorTmul R A (c.comp f) P (c s) x := by
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorTargetModule R S f P
  letI := ringHomTensorAddCommGroup R A (c.comp f) P
  letI := ringHomTensorTargetModule R A (c.comp f) P
  intro s x
  rfl

theorem ringHomTensorCoefficientReduction_surjective :
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorTargetModule R S f P
  letI := ringHomTensorAddCommGroup R A (c.comp f) P
  letI := ringHomTensorTargetModule R A (c.comp f) P
  Function.Surjective c → Function.Surjective (ringHomTensorCoefficientReduction R S A f c P) := by
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorTargetModule R S f P
  letI := ringHomTensorAddCommGroup R A (c.comp f) P
  letI := ringHomTensorTargetModule R A (c.comp f) P
  letI := f.toAlgebra
  letI := (c.comp f).toAlgebra
  let ca : S →ₐ[R] A := { c with commutes' := fun _ => rfl }
  intro hc
  exact tensorSurjectiveReduction_surjective R S A ca P P (LinearMap.id) hc Function.surjective_id

theorem ringHomTensorCoefficientReduction_kernel :
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorTargetModule R S f P
  letI := ringHomTensorAddCommGroup R A (c.comp f) P
  letI := ringHomTensorTargetModule R A (c.comp f) P
  Function.Surjective c → LinearMap.ker (ringHomTensorCoefficientReduction R S A f c P) = (RingHom.ker c • (⊤ : Submodule S (ringHomTensorCarrier R S f P))) := by
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorTargetModule R S f P
  letI := ringHomTensorAddCommGroup R A (c.comp f) P
  letI := ringHomTensorTargetModule R A (c.comp f) P
  letI := f.toAlgebra
  letI := (c.comp f).toAlgebra
  let ca : S →ₐ[R] A := { c with commutes' := fun _ => rfl }
  intro hc
  have h := tensorSurjectiveReduction_kernel R S A ca P P (LinearMap.id) hc
    Function.surjective_id (⊥ : Submodule R P) (by simp)
  have hb : LinearMap.range ((⊥ : Submodule R P).subtype.baseChange S) = ⊥ :=
    Submodule.baseChange_bot (A := S)
  rw [hb, bot_sup_eq] at h
  exact h.symm

theorem ringHomTensorCoefficientReduction_mem_iff :
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorTargetModule R S f P
  letI := ringHomTensorAddCommGroup R A (c.comp f) P
  letI := ringHomTensorTargetModule R A (c.comp f) P
  ∀ (hc : Function.Surjective c) (z : (ringHomTensorCarrier R S f P)), z ∈ (RingHom.ker c • (⊤ : Submodule S (ringHomTensorCarrier R S f P))) ↔ (ringHomTensorCoefficientReduction R S A f c P) z = 0 := by
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorTargetModule R S f P
  letI := ringHomTensorAddCommGroup R A (c.comp f) P
  letI := ringHomTensorTargetModule R A (c.comp f) P
  intro hc z
  rw [← ringHomTensorCoefficientReduction_kernel R S A f c P hc]
  exact LinearMap.mem_ker

end VasiuICM
set_option pp.universes true
#check @VasiuICM.ringHomTensorCoefficientReduction
#print axioms VasiuICM.ringHomTensorCoefficientReduction
#check @VasiuICM.ringHomTensorCoefficientReduction_tmul
#print axioms VasiuICM.ringHomTensorCoefficientReduction_tmul
#check @VasiuICM.ringHomTensorCoefficientReduction_surjective
#print axioms VasiuICM.ringHomTensorCoefficientReduction_surjective
#check @VasiuICM.ringHomTensorCoefficientReduction_kernel
#print axioms VasiuICM.ringHomTensorCoefficientReduction_kernel
#check @VasiuICM.ringHomTensorCoefficientReduction_mem_iff
#print axioms VasiuICM.ringHomTensorCoefficientReduction_mem_iff

import RequestProject.Reuse.RingHomTensorCoefficientReduction
set_option pp.universes true
noncomputable section
namespace VasiuICM
universe uR uS uA uP
variable (R : Type uR) (S : Type uS) (A : Type uA)
  [CommRing R] [CommRing S] [CommRing A]
  (f : R →+* S) (c : S →+* A)
  (P : Type uP) [AddCommGroup P] [Module R P]
def consume_ringHomTensorCoefficientReduction :
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorTargetModule R S f P
  letI := ringHomTensorAddCommGroup R A (c.comp f) P
  letI := ringHomTensorTargetModule R A (c.comp f) P
  (ringHomTensorCarrier R S f P) →ₛₗ[c] (ringHomTensorCarrier R A (c.comp f) P) := ringHomTensorCoefficientReduction R S A f c P

def consume_ringHomTensorCoefficientReduction_tmul :
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorTargetModule R S f P
  letI := ringHomTensorAddCommGroup R A (c.comp f) P
  letI := ringHomTensorTargetModule R A (c.comp f) P
  ∀ (s : S) (x : P), (ringHomTensorCoefficientReduction R S A f c P) (ringHomTensorTmul R S f P s x) = ringHomTensorTmul R A (c.comp f) P (c s) x := ringHomTensorCoefficientReduction_tmul R S A f c P

def consume_ringHomTensorCoefficientReduction_surjective :
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorTargetModule R S f P
  letI := ringHomTensorAddCommGroup R A (c.comp f) P
  letI := ringHomTensorTargetModule R A (c.comp f) P
  Function.Surjective c → Function.Surjective (ringHomTensorCoefficientReduction R S A f c P) := ringHomTensorCoefficientReduction_surjective R S A f c P

def consume_ringHomTensorCoefficientReduction_kernel :
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorTargetModule R S f P
  letI := ringHomTensorAddCommGroup R A (c.comp f) P
  letI := ringHomTensorTargetModule R A (c.comp f) P
  Function.Surjective c → LinearMap.ker (ringHomTensorCoefficientReduction R S A f c P) = (RingHom.ker c • (⊤ : Submodule S (ringHomTensorCarrier R S f P))) := ringHomTensorCoefficientReduction_kernel R S A f c P

def consume_ringHomTensorCoefficientReduction_mem_iff :
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorTargetModule R S f P
  letI := ringHomTensorAddCommGroup R A (c.comp f) P
  letI := ringHomTensorTargetModule R A (c.comp f) P
  ∀ (hc : Function.Surjective c) (z : (ringHomTensorCarrier R S f P)), z ∈ (RingHom.ker c • (⊤ : Submodule S (ringHomTensorCarrier R S f P))) ↔ (ringHomTensorCoefficientReduction R S A f c P) z = 0 := ringHomTensorCoefficientReduction_mem_iff R S A f c P

def consume_reduction_body :
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorTargetModule R S f P
  letI := ringHomTensorAddCommGroup R A (c.comp f) P
  letI := ringHomTensorTargetModule R A (c.comp f) P
  letI := f.toAlgebra
  letI := (c.comp f).toAlgebra
  let ca : S →ₐ[R] A := { c with commutes' := fun _ => rfl }
  (ringHomTensorCoefficientReduction R S A f c P) = tensorSurjectiveReduction R S A ca P P (LinearMap.id) := by
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorTargetModule R S f P
  letI := ringHomTensorAddCommGroup R A (c.comp f) P
  letI := ringHomTensorTargetModule R A (c.comp f) P
  letI := f.toAlgebra
  letI := (c.comp f).toAlgebra
  let ca : S →ₐ[R] A := { c with commutes' := fun _ => rfl }
  rfl

def consume_reduction_constructor :
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorTargetModule R S f P
  letI := ringHomTensorAddCommGroup R A (c.comp f) P
  letI := ringHomTensorTargetModule R A (c.comp f) P
  (ringHomTensorCoefficientReduction R S A f c P) = ({
    toFun := fun z => (ringHomTensorCoefficientReduction R S A f c P) z
    map_add' := (ringHomTensorCoefficientReduction R S A f c P).map_add
    map_smul' := (ringHomTensorCoefficientReduction R S A f c P).map_smulₛₗ } : (ringHomTensorCarrier R S f P) →ₛₗ[c] (ringHomTensorCarrier R A (c.comp f) P)) := by
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorTargetModule R S f P
  letI := ringHomTensorAddCommGroup R A (c.comp f) P
  letI := ringHomTensorTargetModule R A (c.comp f) P
  rfl
end VasiuICM

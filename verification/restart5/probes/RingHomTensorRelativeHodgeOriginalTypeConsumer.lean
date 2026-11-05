import RequestProject.Reuse.RingHomTensorRelativeHodge

set_option pp.universes true
noncomputable section
namespace RingHomTensorRelativeHodgeOriginalConsumer
open VasiuICM TensorProduct
universe uR uS uP uL
variable (R : Type uR) (S : Type uS) [CommRing R] [CommRing S]
  (i : R →+* S) (P : Type uP) [AddCommGroup P] [Module R P]
  (L : Type uL) [AddCommGroup L] [Module R L]

def consume_ringHomTensorSourceModule :
    letI := ringHomTensorAddCommGroup R S i P;
    Module R (ringHomTensorCarrier R S i P) :=
  VasiuICM.ringHomTensorSourceModule R S i P

theorem consume_ringHomTensorSourceModule_eq_compHomTensor :
    ringHomTensorSourceModule R S i P =
      (letI := Module.compHom S i
       inferInstanceAs (Module R (S ⊗[R] P))) :=
  VasiuICM.ringHomTensorSourceModule_eq_compHomTensor R S i P

theorem consume_ringHomTensorSourceTargetTower :
    letI := i.toAlgebra;
    letI := ringHomTensorAddCommGroup R S i P;
    letI := ringHomTensorSourceModule R S i P;
    letI := ringHomTensorTargetModule R S i P;
    IsScalarTower R S (ringHomTensorCarrier R S i P) :=
  VasiuICM.ringHomTensorSourceTargetTower R S i P

theorem consume_ringHomTensorSource_smul (r : R) (s : S) (x : P) :
    @SMul.smul R (ringHomTensorCarrier R S i P)
      (ringHomTensorSourceModule R S i P).toSMul r (ringHomTensorTmul R S i P s x) =
      ringHomTensorTmul R S i P (i r * s) x :=
  VasiuICM.ringHomTensorSource_smul R S i P r s x

def consume_ringHomTensorRelativeHodge :
    letI := ringHomTensorAddCommGroup R S i P;
    letI := ringHomTensorSourceModule R S i P;
    letI := ringHomTensorTargetModule R S i P;
    (Q : Submodule S (ringHomTensorCarrier R S i P)) →
    (j : L →ₗ[R] ringHomTensorCarrier R S i P) → Submodule R L :=
  VasiuICM.ringHomTensorRelativeHodge R S i P L

theorem consume_ringHomTensorRelativeHodge_mem :
    letI := ringHomTensorAddCommGroup R S i P;
    letI := ringHomTensorSourceModule R S i P;
    letI := ringHomTensorTargetModule R S i P;
    ∀ (Q : Submodule S (ringHomTensorCarrier R S i P))
      (j : L →ₗ[R] ringHomTensorCarrier R S i P) (x : L),
      x ∈ ringHomTensorRelativeHodge R S i P L Q j ↔ j x ∈ Q :=
  VasiuICM.ringHomTensorRelativeHodge_mem R S i P L

def consume_ringHomTensorRelativeHodgeToHodge :
    letI := i.toAlgebra;
    letI := ringHomTensorAddCommGroup R S i P;
    letI := ringHomTensorSourceModule R S i P;
    letI := ringHomTensorTargetModule R S i P;
    letI := ringHomTensorSourceTargetTower R S i P;
    (Q : Submodule S (ringHomTensorCarrier R S i P)) →
    (j : L →ₗ[R] ringHomTensorCarrier R S i P) →
    ringHomTensorRelativeHodge R S i P L Q j →ₗ[R] Q.restrictScalars R :=
  VasiuICM.ringHomTensorRelativeHodgeToHodge R S i P L

theorem consume_ringHomTensorRelativeHodgeToHodge_coe :
    letI := i.toAlgebra;
    letI := ringHomTensorAddCommGroup R S i P;
    letI := ringHomTensorSourceModule R S i P;
    letI := ringHomTensorTargetModule R S i P;
    letI := ringHomTensorSourceTargetTower R S i P;
    ∀ (Q : Submodule S (ringHomTensorCarrier R S i P))
      (j : L →ₗ[R] ringHomTensorCarrier R S i P)
      (x : ringHomTensorRelativeHodge R S i P L Q j),
      (ringHomTensorRelativeHodgeToHodge R S i P L Q j x : ringHomTensorCarrier R S i P) =
        j (x : L) :=
  VasiuICM.ringHomTensorRelativeHodgeToHodge_coe R S i P L

end RingHomTensorRelativeHodgeOriginalConsumer

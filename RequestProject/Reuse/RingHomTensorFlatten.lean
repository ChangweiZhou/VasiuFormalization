import RequestProject.Reuse.RingHomScalarExtensionData
import Mathlib.LinearAlgebra.TensorProduct.Tower
noncomputable section
namespace VasiuICM
universe uR uS uT uP
variable (R : Type uR) (S : Type uS) (T : Type uT) [CommRing R] [CommRing S] [CommRing T]
  (i : R →+* S) (j : S →+* T) (P : Type uP) [AddCommGroup P] [Module R P]
def ringHomTensorFlatten :
  letI := ringHomTensorAddCommGroup R S i P;
  letI := ringHomTensorTargetModule R S i P;
  letI := ringHomTensorAddCommGroup S T j (ringHomTensorCarrier R S i P);
  letI := ringHomTensorTargetModule S T j (ringHomTensorCarrier R S i P);
  letI := ringHomTensorAddCommGroup R T (j.comp i) P;
  letI := ringHomTensorTargetModule R T (j.comp i) P;
  (ringHomTensorCarrier S T j (ringHomTensorCarrier R S i P)) ≃ₗ[T] (ringHomTensorCarrier R T (j.comp i) P) := by
  letI := ringHomTensorAddCommGroup R S i P
  letI := ringHomTensorTargetModule R S i P
  letI := ringHomTensorAddCommGroup S T j (ringHomTensorCarrier R S i P)
  letI := ringHomTensorTargetModule S T j (ringHomTensorCarrier R S i P)
  letI := ringHomTensorAddCommGroup R T (j.comp i) P
  letI := ringHomTensorTargetModule R T (j.comp i) P
  letI := i.toAlgebra
  letI := j.toAlgebra
  letI := (j.comp i).toAlgebra
  letI : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T P

theorem ringHomTensorFlatten_tmul (v : T) (w : S) (x : P) :
  letI := ringHomTensorAddCommGroup R S i P;
  letI := ringHomTensorTargetModule R S i P;
  letI := ringHomTensorAddCommGroup S T j (ringHomTensorCarrier R S i P);
  letI := ringHomTensorTargetModule S T j (ringHomTensorCarrier R S i P);
  letI := ringHomTensorAddCommGroup R T (j.comp i) P;
  letI := ringHomTensorTargetModule R T (j.comp i) P;
  ringHomTensorFlatten R S T i j P (ringHomTensorTmul S T j (ringHomTensorCarrier R S i P) v (ringHomTensorTmul R S i P w x)) =
    ringHomTensorTmul R T (j.comp i) P (j w * v) x := by
  letI := ringHomTensorAddCommGroup R S i P
  letI := ringHomTensorTargetModule R S i P
  letI := ringHomTensorAddCommGroup S T j (ringHomTensorCarrier R S i P)
  letI := ringHomTensorTargetModule S T j (ringHomTensorCarrier R S i P)
  letI := ringHomTensorAddCommGroup R T (j.comp i) P
  letI := ringHomTensorTargetModule R T (j.comp i) P
  rfl

theorem ringHomTensorFlatten_symm_tmul (v : T) (x : P) :
  letI := ringHomTensorAddCommGroup R S i P;
  letI := ringHomTensorTargetModule R S i P;
  letI := ringHomTensorAddCommGroup S T j (ringHomTensorCarrier R S i P);
  letI := ringHomTensorTargetModule S T j (ringHomTensorCarrier R S i P);
  letI := ringHomTensorAddCommGroup R T (j.comp i) P;
  letI := ringHomTensorTargetModule R T (j.comp i) P;
  (ringHomTensorFlatten R S T i j P).symm (ringHomTensorTmul R T (j.comp i) P v x) =
    ringHomTensorTmul S T j (ringHomTensorCarrier R S i P) v (ringHomTensorTmul R S i P 1 x) := by
  letI := ringHomTensorAddCommGroup R S i P
  letI := ringHomTensorTargetModule R S i P
  letI := ringHomTensorAddCommGroup S T j (ringHomTensorCarrier R S i P)
  letI := ringHomTensorTargetModule S T j (ringHomTensorCarrier R S i P)
  letI := ringHomTensorAddCommGroup R T (j.comp i) P
  letI := ringHomTensorTargetModule R T (j.comp i) P
  rfl
end VasiuICM
set_option pp.universes true
#check @VasiuICM.ringHomTensorFlatten
#print axioms VasiuICM.ringHomTensorFlatten
#check @VasiuICM.ringHomTensorFlatten_tmul
#print axioms VasiuICM.ringHomTensorFlatten_tmul
#check @VasiuICM.ringHomTensorFlatten_symm_tmul
#print axioms VasiuICM.ringHomTensorFlatten_symm_tmul

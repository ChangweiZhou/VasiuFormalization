import RequestProject.Reuse.RingHomTensorFlatten
set_option pp.universes true
noncomputable section
namespace VasiuICM
universe uR uS uT uP
variable (R : Type uR) (S : Type uS) (T : Type uT) [CommRing R] [CommRing S] [CommRing T]
  (i : R →+* S) (j : S →+* T) (P : Type uP) [AddCommGroup P] [Module R P]
example :
  letI := ringHomTensorAddCommGroup R S i P;
  letI := ringHomTensorTargetModule R S i P;
  letI := ringHomTensorAddCommGroup S T j (ringHomTensorCarrier R S i P);
  letI := ringHomTensorTargetModule S T j (ringHomTensorCarrier R S i P);
  letI := ringHomTensorAddCommGroup R T (j.comp i) P;
  letI := ringHomTensorTargetModule R T (j.comp i) P;
  (ringHomTensorCarrier S T j (ringHomTensorCarrier R S i P)) ≃ₗ[T] (ringHomTensorCarrier R T (j.comp i) P) := ringHomTensorFlatten R S T i j P

example (v : T) (w : S) (x : P) :
  letI := ringHomTensorAddCommGroup R S i P;
  letI := ringHomTensorTargetModule R S i P;
  letI := ringHomTensorAddCommGroup S T j (ringHomTensorCarrier R S i P);
  letI := ringHomTensorTargetModule S T j (ringHomTensorCarrier R S i P);
  letI := ringHomTensorAddCommGroup R T (j.comp i) P;
  letI := ringHomTensorTargetModule R T (j.comp i) P;
  ringHomTensorFlatten R S T i j P (ringHomTensorTmul S T j (ringHomTensorCarrier R S i P) v (ringHomTensorTmul R S i P w x)) =
    ringHomTensorTmul R T (j.comp i) P (j w * v) x := ringHomTensorFlatten_tmul R S T i j P v w x

example (v : T) (x : P) :
  letI := ringHomTensorAddCommGroup R S i P;
  letI := ringHomTensorTargetModule R S i P;
  letI := ringHomTensorAddCommGroup S T j (ringHomTensorCarrier R S i P);
  letI := ringHomTensorTargetModule S T j (ringHomTensorCarrier R S i P);
  letI := ringHomTensorAddCommGroup R T (j.comp i) P;
  letI := ringHomTensorTargetModule R T (j.comp i) P;
  (ringHomTensorFlatten R S T i j P).symm (ringHomTensorTmul R T (j.comp i) P v x) =
    ringHomTensorTmul S T j (ringHomTensorCarrier R S i P) v (ringHomTensorTmul R S i P 1 x) := ringHomTensorFlatten_symm_tmul R S T i j P v x

end VasiuICM

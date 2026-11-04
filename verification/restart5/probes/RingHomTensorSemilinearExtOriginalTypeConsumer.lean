import RequestProject.Reuse.RingHomTensorSemilinearExt

noncomputable section
namespace VasiuICM
open TensorProduct
variable (A : Type*) (B : Type*) [CommRing A] [CommRing B] (f : A →+* B)
  (P : Type*) [AddCommGroup P] [Module A P]
  (N : Type*) [AddCommGroup N] [Module B N] (τ : B →+* B)

example :
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f P
    ∀ (d1 d2 : ringHomTensorCarrier A B f P →ₛₗ[τ] N),
      (∀ v : P, d1 (ringHomTensorTmul A B f P 1 v) = d2 (ringHomTensorTmul A B f P 1 v)) →
      d1 = d2 :=
  ringHomTensorSemilinear_ext_tmul_one A B f P N τ

end VasiuICM

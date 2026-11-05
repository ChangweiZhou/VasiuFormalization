import RequestProject.Reuse.RingHomTensorSemilinearTargetExt
noncomputable section
namespace TensorTargetExtConsumer
open VasiuICM
open TensorProduct
universe uA uB uC uP uN
variable (A : Type uA) (B : Type uB) [CommRing A] [CommRing B] (f : A →+* B)
  (P : Type uP) [AddCommGroup P] [Module A P]
  (C : Type uC) [CommRing C] (N : Type uN) [AddCommGroup N] [Module C N] (τ : B →+* C)

theorem consume_ringHomTensorSemilinearTarget_ext_tmul_one :
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f P
    ∀ (d1 d2 : ringHomTensorCarrier A B f P →ₛₗ[τ] N),
      (∀ v : P, d1 (ringHomTensorTmul A B f P 1 v) = d2 (ringHomTensorTmul A B f P 1 v)) →
      d1 = d2 := by
  exact VasiuICM.ringHomTensorSemilinearTarget_ext_tmul_one A B f P C N τ
end TensorTargetExtConsumer

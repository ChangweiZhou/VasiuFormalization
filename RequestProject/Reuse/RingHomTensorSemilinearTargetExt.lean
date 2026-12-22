import RequestProject.Reuse.NormalOriginalSourceBaseChange

noncomputable section
namespace VasiuICM
open TensorProduct
universe uA uB uC uP uN
variable (A : Type uA) (B : Type uB) [CommRing A] [CommRing B] (f : A →+* B)
  (P : Type uP) [AddCommGroup P] [Module A P]
  (C : Type uC) [CommRing C] (N : Type uN) [AddCommGroup N] [Module C N] (τ : B →+* C)

theorem ringHomTensorSemilinearTarget_ext_tmul_one :
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f P
    ∀ (d1 d2 : ringHomTensorCarrier A B f P →ₛₗ[τ] N),
      (∀ v : P, d1 (ringHomTensorTmul A B f P 1 v) = d2 (ringHomTensorTmul A B f P 1 v)) →
      d1 = d2 := by
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorTargetModule A B f P
  intro d1 d2 h
  apply LinearMap.ext
  intro x
  letI := f.toAlgebra
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul b v =>
    change d1 (ringHomTensorTmul A B f P b v) = d2 (ringHomTensorTmul A B f P b v)
    have hb : b • ringHomTensorTmul A B f P 1 v = ringHomTensorTmul A B f P b v := by
      simpa only [mul_one] using! ringHomTensorTarget_smul A B f P b 1 v
    rw [← hb, LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, h]
  | add x y hx hy => simp only [map_add, hx, hy]

end VasiuICM

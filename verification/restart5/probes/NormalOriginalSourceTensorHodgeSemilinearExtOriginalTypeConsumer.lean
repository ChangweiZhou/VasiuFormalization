import RequestProject.Reuse.NormalOriginalSourceTensorHodgeSemilinearExt

noncomputable section
namespace VasiuICM
open TensorProduct
variable (A : Type*) (B : Type*) [CommRing A] [CommRing B] (f : A →+* B)
  (P : Type*) [AddCommGroup P] [Module A P]
  (N : Type*) [AddCommGroup N] [Module B N] (τ : B →+* B)

variable (Q : Submodule A P)

example :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    ∀ (d1 d2 : (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)) →ₛₗ[τ] N),
      (∀ q : Q, d1 (normalOriginalSourceTensorHodgeGenerator A B f P Q q) =
        d2 (normalOriginalSourceTensorHodgeGenerator A B f P Q q)) →
      d1 = d2 :=
  normalOriginalSourceTensorHodgeSemilinear_ext_generator A B f P N τ Q

end VasiuICM

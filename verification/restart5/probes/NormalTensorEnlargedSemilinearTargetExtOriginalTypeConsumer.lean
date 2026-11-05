import RequestProject.Reuse.NormalTensorEnlargedSemilinearTargetExt
noncomputable section
namespace VasiuICM
universe uA uB uC uP uN
variable (A : Type uA) (B : Type uB) [CommRing A] [CommRing B] (f : A →+* B)
  (J : Ideal B) (P : Type uP) [AddCommGroup P] [Module A P] (Q : Submodule A P)
  (C : Type uC) [CommRing C] (N : Type uN) [AddCommGroup N] [Module C N] (τ : B →+* C)

/-- Generator uniqueness on the actual enlarged tensor Hodge submodule. -/
theorem consumer_normalTensorEnlargedDivided_target_ext :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    ∀ (d1 d2 : ↥((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))) : Submodule B (ringHomTensorCarrier A B f P)) →ₛₗ[τ] N),
      (∀ q : Q, d1 (normalTensorEnlargedHodgeGenerator A B f J P Q q) =
        d2 (normalTensorEnlargedHodgeGenerator A B f J P Q q)) →
      (∀ (a : J) (v : ringHomTensorCarrier A B f P)
        (q : ↥((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))) : Submodule B (ringHomTensorCarrier A B f P))),
        (q : ringHomTensorCarrier A B f P) = (a:B) • v → d1 q = d2 q) →
      d1 = d2 := by
  exact normalTensorEnlargedDivided_target_ext A B f J P Q C N τ

end VasiuICM

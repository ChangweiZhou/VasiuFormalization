import RequestProject.Reuse.NormalTensorEnlargedSemilinearExt
noncomputable section
namespace EnlargedExtConsumer
open VasiuICM
universe uA uB uP uN
variable (A : Type uA) (B : Type uB) [CommRing A] [CommRing B] (f : A →+* B)
  (J : Ideal B) (P : Type uP) [AddCommGroup P] [Module A P] (Q : Submodule A P)
  (N : Type uN) [AddCommGroup N] [Module B N] (τ : B →+* B)

theorem consume_normalTensorEnlargedDivided_ext :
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
  exact VasiuICM.normalTensorEnlargedDivided_ext A B f J P Q N τ

theorem consume_normalTensorEnlargedOperators_unique :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    ∀ (F1 F2 : ringHomTensorCarrier A B f P →ₛₗ[τ] ringHomTensorCarrier A B f P)
      (D1 D2 : ↥((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))) : Submodule B (ringHomTensorCarrier A B f P)) →ₛₗ[τ] ringHomTensorCarrier A B f P)
      (δ : J →ₛₗ[τ] B),
      (∀ v : P, F1 (ringHomTensorTmul A B f P 1 v) = F2 (ringHomTensorTmul A B f P 1 v)) →
      (∀ q : Q, D1 (normalTensorEnlargedHodgeGenerator A B f J P Q q) =
        D2 (normalTensorEnlargedHodgeGenerator A B f J P Q q)) →
      (∀ (a : J) (v : ringHomTensorCarrier A B f P) (q : ↥((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))) : Submodule B (ringHomTensorCarrier A B f P))),
        (q : ringHomTensorCarrier A B f P) = (a:B) • v → D1 q = δ a • F1 v) →
      (∀ (a : J) (v : ringHomTensorCarrier A B f P) (q : ↥((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))) : Submodule B (ringHomTensorCarrier A B f P))),
        (q : ringHomTensorCarrier A B f P) = (a:B) • v → D2 q = δ a • F2 v) →
      F1 = F2 ∧ D1 = D2 := by
  exact VasiuICM.normalTensorEnlargedOperators_unique A B f J P Q τ

end EnlargedExtConsumer

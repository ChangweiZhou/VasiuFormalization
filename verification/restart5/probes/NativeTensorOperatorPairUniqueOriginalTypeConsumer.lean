import RequestProject.Reuse.NativeTensorOperatorPairUnique

noncomputable section
namespace VasiuICM
variable (A : Type*) (B : Type*) [CommRing A] [CommRing B] (f : A →+* B)
  (P : Type*) [AddCommGroup P] [Module A P] (Q : Submodule A P)
  (τ : B →+* B)

example :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    ∀ (σ : A →+* A) (F : P →ₛₗ[σ] P) (D : Q →ₛₗ[σ] P),
    (∃ ops : ((ringHomTensorCarrier A B f P) →ₛₗ[τ] (ringHomTensorCarrier A B f P)) × ((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)) →ₛₗ[τ] (ringHomTensorCarrier A B f P)),
      (∀ v : P, ops.1 (ringHomTensorTmul A B f P 1 v) = ringHomTensorTmul A B f P 1 (F v)) ∧
      (∀ q : Q, ops.2 (normalOriginalSourceTensorHodgeGenerator A B f P Q q) =
        ringHomTensorTmul A B f P 1 (D q))) →
    ∃! ops : ((ringHomTensorCarrier A B f P) →ₛₗ[τ] (ringHomTensorCarrier A B f P)) × ((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)) →ₛₗ[τ] (ringHomTensorCarrier A B f P)),
      (∀ v : P, ops.1 (ringHomTensorTmul A B f P 1 v) = ringHomTensorTmul A B f P 1 (F v)) ∧
      (∀ q : Q, ops.2 (normalOriginalSourceTensorHodgeGenerator A B f P Q q) =
        ringHomTensorTmul A B f P 1 (D q)) :=
  nativeTensorOperatorPair_existsUnique_of_exists A B f P Q τ

end VasiuICM

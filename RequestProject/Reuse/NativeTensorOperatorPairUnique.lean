import RequestProject.Reuse.NormalOriginalSourceTensorHodgeSemilinearExt

noncomputable section
namespace VasiuICM
universe uA uB uP
variable (A : Type uA) (B : Type uB) [CommRing A] [CommRing B] (f : A →+* B)
  (P : Type uP) [AddCommGroup P] [Module A P] (Q : Submodule A P)
  (τ : B →+* B)

theorem nativeTensorOperatorPair_existsUnique_of_exists :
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
        ringHomTensorTmul A B f P 1 (D q)) := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  intro σ F D hex
  obtain ⟨ops, hF, hD⟩ := hex
  refine ⟨ops, ⟨hF, hD⟩, ?_⟩
  intro other hother
  apply Prod.ext
  · apply ringHomTensorSemilinear_ext_tmul_one A B f P (ringHomTensorCarrier A B f P) τ
    intro v
    exact (hother.1 v).trans (hF v).symm
  · apply normalOriginalSourceTensorHodgeSemilinear_ext_generator
      A B f P (ringHomTensorCarrier A B f P) τ Q
    intro q
    exact (hother.2 q).trans (hD q).symm

end VasiuICM

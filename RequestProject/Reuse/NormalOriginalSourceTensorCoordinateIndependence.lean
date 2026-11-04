import RequestProject.Reuse.NormalOriginalSourceTensorHodgeSemilinearExt

noncomputable section
namespace VasiuICM
universe uA uB uL uT uL2 uT2 uP
variable (A : Type uA) (B : Type uB) [CommRing A] [CommRing B] (f : A →+* B)
  (I : Ideal A) (J : Ideal B) (hf : Function.Surjective f) (hIJ : Ideal.comap f J = I)
  (l : Type uL) (t : Type uT) (l2 : Type uL2) (t2 : Type uT2)
  [Fintype l] [Fintype t] [Fintype l2] [Fintype t2]
  (P : Type uP) [AddCommGroup P] [Module A P] (Q : Submodule A P)
  (e : ((l → A) × (t → A)) ≃ₗ[A] P)
  (e2 : ((l2 → A) × (t2 → A)) ≃ₗ[A] P)
  (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I l t))
  (hQ2 : Q.comap e2.toLinearMap = LinearMap.range (idealNormalInclusion A I l2 t2))
  (τ : B →+* B) (δB : J →ₛₗ[τ] B) (θB : B)
  (U : ((l → A) × (t → A)) ≃ₗ[A] ((l → A) × (t → A)))
  (U2 : ((l2 → A) × (t2 → A)) ≃ₗ[A] ((l2 → A) × (t2 → A)))

include hf hIJ hQ hQ2

theorem normalOriginalSourceTensorFrobenius_eq_of_original_readbacks :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    ∀ (σ : A →+* A) (F : P →ₛₗ[σ] P),
      (∀ v : P, normalOriginalSourceTensorFrobenius A B f l t P e τ θB U (ringHomTensorTmul A B f P 1 v) = ringHomTensorTmul A B f P 1 (F v)) →
      (∀ v : P, normalOriginalSourceTensorFrobenius A B f l2 t2 P e2 τ θB U2 (ringHomTensorTmul A B f P 1 v) = ringHomTensorTmul A B f P 1 (F v)) →
      normalOriginalSourceTensorFrobenius A B f l t P e τ θB U = normalOriginalSourceTensorFrobenius A B f l2 t2 P e2 τ θB U2 := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  intro σ F h1 h2
  apply ringHomTensorSemilinear_ext_tmul_one A B f P (ringHomTensorCarrier A B f P) τ
  intro v
  exact (h1 v).trans (h2 v).symm

theorem normalOriginalSourceTensorDivided_eq_of_original_readbacks :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    ∀ (σ : A →+* A) (D : Q →ₛₗ[σ] P),
      (∀ q : Q, normalOriginalSourceTensorDivided A B f I J l t P Q e hQ hIJ hf τ δB U (normalOriginalSourceTensorHodgeGenerator A B f P Q q) = ringHomTensorTmul A B f P 1 (D q)) →
      (∀ q : Q, normalOriginalSourceTensorDivided A B f I J l2 t2 P Q e2 hQ2 hIJ hf τ δB U2 (normalOriginalSourceTensorHodgeGenerator A B f P Q q) = ringHomTensorTmul A B f P 1 (D q)) →
      normalOriginalSourceTensorDivided A B f I J l t P Q e hQ hIJ hf τ δB U = normalOriginalSourceTensorDivided A B f I J l2 t2 P Q e2 hQ2 hIJ hf τ δB U2 := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  intro σ D h1 h2
  apply normalOriginalSourceTensorHodgeSemilinear_ext_generator
    A B f P (ringHomTensorCarrier A B f P) τ Q
  intro q
  exact (h1 q).trans (h2 q).symm

end VasiuICM

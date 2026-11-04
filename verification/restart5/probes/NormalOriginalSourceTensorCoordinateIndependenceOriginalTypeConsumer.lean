import RequestProject.Reuse.NormalOriginalSourceTensorCoordinateIndependence

noncomputable section
namespace VasiuICM
variable (A : Type*) (B : Type*) [CommRing A] [CommRing B] (f : A →+* B)
  (I : Ideal A) (J : Ideal B) (hf : Function.Surjective f) (hIJ : Ideal.comap f J = I)
  (l : Type*) (t : Type*) (l2 : Type*) (t2 : Type*)
  [Fintype l] [Fintype t] [Fintype l2] [Fintype t2]
  (P : Type*) [AddCommGroup P] [Module A P] (Q : Submodule A P)
  (e : ((l → A) × (t → A)) ≃ₗ[A] P)
  (e2 : ((l2 → A) × (t2 → A)) ≃ₗ[A] P)
  (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I l t))
  (hQ2 : Q.comap e2.toLinearMap = LinearMap.range (idealNormalInclusion A I l2 t2))
  (τ : B →+* B) (δB : J →ₛₗ[τ] B) (θB : B)
  (U : ((l → A) × (t → A)) ≃ₗ[A] ((l → A) × (t → A)))
  (U2 : ((l2 → A) × (t2 → A)) ≃ₗ[A] ((l2 → A) × (t2 → A)))

include hf hIJ hQ hQ2

example :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    ∀ (σ : A →+* A) (F : P →ₛₗ[σ] P),
      (∀ v : P, normalOriginalSourceTensorFrobenius A B f l t P e τ θB U (ringHomTensorTmul A B f P 1 v) = ringHomTensorTmul A B f P 1 (F v)) →
      (∀ v : P, normalOriginalSourceTensorFrobenius A B f l2 t2 P e2 τ θB U2 (ringHomTensorTmul A B f P 1 v) = ringHomTensorTmul A B f P 1 (F v)) →
      normalOriginalSourceTensorFrobenius A B f l t P e τ θB U = normalOriginalSourceTensorFrobenius A B f l2 t2 P e2 τ θB U2 :=
  normalOriginalSourceTensorFrobenius_eq_of_original_readbacks A B f I J hf hIJ l t l2 t2 P Q e e2 hQ hQ2 τ θB U U2

example :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    ∀ (σ : A →+* A) (D : Q →ₛₗ[σ] P),
      (∀ q : Q, normalOriginalSourceTensorDivided A B f I J l t P Q e hQ hIJ hf τ δB U (normalOriginalSourceTensorHodgeGenerator A B f P Q q) = ringHomTensorTmul A B f P 1 (D q)) →
      (∀ q : Q, normalOriginalSourceTensorDivided A B f I J l2 t2 P Q e2 hQ2 hIJ hf τ δB U2 (normalOriginalSourceTensorHodgeGenerator A B f P Q q) = ringHomTensorTmul A B f P 1 (D q)) →
      normalOriginalSourceTensorDivided A B f I J l t P Q e hQ hIJ hf τ δB U = normalOriginalSourceTensorDivided A B f I J l2 t2 P Q e2 hQ2 hIJ hf τ δB U2 :=
  normalOriginalSourceTensorDivided_eq_of_original_readbacks A B f I J hf hIJ l t l2 t2 P Q e e2 hQ hQ2 τ δB U U2

end VasiuICM

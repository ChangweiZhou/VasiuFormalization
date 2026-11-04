import RequestProject.Reuse.NormalOriginalSourceTensorOperatorAction

noncomputable section
namespace VasiuICM
open TensorProduct
variable (A : Type*) (B : Type*) [CommRing A] [CommRing B] (f : A →+* B)
  (I : Ideal A) (J : Ideal B) (l : Type*) (t : Type*) [Fintype l] [Fintype t]
  (P : Type*) [AddCommGroup P] [Module A P]
  (Q : Submodule A P) (e : ((l → A) × (t → A)) ≃ₗ[A] P)
  (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I l t))
  (hIJ : Ideal.comap f J = I) (hf : Function.Surjective f)

variable (τ : B →+* B) (δB : J →ₛₗ[τ] B) (θB : B)
  (U : ((l → A) × (t → A)) ≃ₗ[A] ((l → A) × (t → A)))

include hQ hIJ hf

example
    (hθ : ∀ a : J, τ (a : B) = θB * δB a) :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    ∀ (a : J) (v : ringHomTensorCarrier A B f P) (q : LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)),
      (q : ringHomTensorCarrier A B f P) = (a : B) • v →
      normalOriginalSourceTensorDivided A B f I J l t P Q e hQ hIJ hf τ δB U q = δB a • normalOriginalSourceTensorFrobenius A B f l t P e τ θB U v :=
  normalOriginalSourceTensorOperators_ideal_action A B f I J l t P Q e hQ hIJ hf τ δB θB U hθ

end VasiuICM

import RequestProject.Reuse.NormalOriginalSourceTensorOperatorGeneration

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
    (a0 : J) (ha0 : δB a0 = 1) :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    Submodule.span B (Set.range (normalOriginalSourceTensorDivided A B f I J l t P Q e hQ hIJ hf τ δB U)) = ⊤ :=
  normalOriginalSourceTensorDivided_span A B f I J l t P Q e hQ hIJ hf τ δB U a0 ha0

end VasiuICM

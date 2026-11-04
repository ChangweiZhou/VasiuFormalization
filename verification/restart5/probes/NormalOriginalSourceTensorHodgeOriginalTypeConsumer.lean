import RequestProject.Reuse.NormalOriginalSourceTensorHodge

noncomputable section
namespace VasiuICM
open TensorProduct
variable (A : Type*) (B : Type*) [CommRing A] [CommRing B] (f : A →+* B)
  (I : Ideal A) (J : Ideal B) (l : Type*) (t : Type*) [Fintype l] [Fintype t]
  (P : Type*) [AddCommGroup P] [Module A P]
  (Q : Submodule A P) (e : ((l → A) × (t → A)) ≃ₗ[A] P)
  (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I l t))
  (hIJ : Ideal.comap f J = I) (hf : Function.Surjective f)

include hQ hIJ hf

example :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)).map (normalOriginalSourceBaseChange A B f l t P e).toLinearMap =
      LinearMap.range (idealNormalInclusion B J l t) :=
  normalOriginalSourceTensorHodge_image A B f I J l t P Q e hQ hIJ hf

example :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)) ≃ₗ[B] (LinearMap.range (idealNormalInclusion B J l t)) :=
  normalOriginalSourceTensorHodgeEquiv A B f I J l t P Q e hQ hIJ hf

example (q : Q) :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    normalOriginalSourceTensorHodgeEquiv A B f I J l t P Q e hQ hIJ hf
      ⟨ringHomTensorTmul A B f P 1 (q:P),
        ⟨ringHomTensorTmul A B f Q 1 q, rfl⟩⟩ =
      normalOriginalSourceQReduction A B f I J l t P Q e hQ hIJ q :=
  normalOriginalSourceTensorHodgeEquiv_tmul_one A B f I J l t P Q e hQ hIJ hf q

end VasiuICM

import RequestProject.Reuse.NormalOriginalSourceTensorHodge
noncomputable section
namespace VasiuICM
open TensorProduct
universe uA uB uL uT uP
variable (A : Type uA) (B : Type uB) [CommRing A] [CommRing B] (f : A →+* B)
  (I : Ideal A) (J : Ideal B) (l : Type uL) (t : Type uT) [Fintype l] [Fintype t]
  (P : Type uP) [AddCommGroup P] [Module A P]
  (Q : Submodule A P) (e : ((l → A) × (t → A)) ≃ₗ[A] P)
  (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I l t))
  (hIJ : Ideal.comap f J = I) (hf : Function.Surjective f)

include hQ hIJ hf

theorem normalOriginalSourceTensorHodgeEquiv_coe :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    ∀ q : LinearMap.range (ringHomTensorMap A B f Q P Q.subtype),
      ((normalOriginalSourceTensorHodgeEquiv A B f I J l t P Q e hQ hIJ hf q : LinearMap.range (idealNormalInclusion B J l t)) : ((l → B) × (t → B))) =
        normalOriginalSourceBaseChange A B f l t P e (q : ringHomTensorCarrier A B f P) := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  intro q
  rfl

theorem normalOriginalSourceTensorHodgeEquiv_symm_coe :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    ∀ q : LinearMap.range (idealNormalInclusion B J l t),
      (((normalOriginalSourceTensorHodgeEquiv A B f I J l t P Q e hQ hIJ hf).symm q : LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)) : ringHomTensorCarrier A B f P) =
        (normalOriginalSourceBaseChange A B f l t P e).symm (q : ((l → B) × (t → B))) := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  intro q
  rfl

end VasiuICM

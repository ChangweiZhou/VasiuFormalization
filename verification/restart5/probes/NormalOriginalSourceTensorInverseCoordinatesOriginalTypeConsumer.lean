import RequestProject.Reuse.NormalOriginalSourceTensorInverseCoordinates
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
    (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)).comap (normalOriginalSourceBaseChange A B f l t P e).symm.toLinearMap =
      LinearMap.range (idealNormalInclusion B J l t) :=
  normalOriginalSourceTensor_inverse_normalCoordinates A B f I J l t P Q e hQ hIJ hf

example :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    normalCoordinateSubmoduleEquiv B (ringHomTensorCarrier A B f P) J l t
      (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)) (normalOriginalSourceBaseChange A B f l t P e).symm
      (normalOriginalSourceTensor_inverse_normalCoordinates A B f I J l t P Q e hQ hIJ hf) =
      (normalOriginalSourceTensorHodgeEquiv A B f I J l t P Q e hQ hIJ hf).symm :=
  normalOriginalSourceTensor_inverse_hodgeEquiv A B f I J l t P Q e hQ hIJ hf

end VasiuICM

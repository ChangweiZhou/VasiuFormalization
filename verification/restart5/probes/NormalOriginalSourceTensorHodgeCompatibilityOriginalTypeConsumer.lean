import RequestProject.Reuse.NormalOriginalSourceTensorHodgeCompatibility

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
    ∀ q : LinearMap.range (ringHomTensorMap A B f Q P Q.subtype),
      ((normalOriginalSourceTensorHodgeEquiv A B f I J l t P Q e hQ hIJ hf q : LinearMap.range (idealNormalInclusion B J l t)) : ((l → B) × (t → B))) =
        normalOriginalSourceBaseChange A B f l t P e (q : ringHomTensorCarrier A B f P) :=
  normalOriginalSourceTensorHodgeEquiv_coe A B f I J l t P Q e hQ hIJ hf

example :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    ∀ q : LinearMap.range (idealNormalInclusion B J l t),
      (((normalOriginalSourceTensorHodgeEquiv A B f I J l t P Q e hQ hIJ hf).symm q : LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)) : ringHomTensorCarrier A B f P) =
        (normalOriginalSourceBaseChange A B f l t P e).symm (q : ((l → B) × (t → B))) :=
  normalOriginalSourceTensorHodgeEquiv_symm_coe A B f I J l t P Q e hQ hIJ hf

end VasiuICM

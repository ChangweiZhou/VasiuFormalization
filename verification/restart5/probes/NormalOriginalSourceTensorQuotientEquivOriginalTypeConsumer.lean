import RequestProject.Reuse.NormalOriginalSourceTensorQuotientEquiv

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
    ((ringHomTensorCarrier A B f P) ⧸ (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype))) ≃ₗ[B] (((l → B) × (t → B)) ⧸ (LinearMap.range (idealNormalInclusion B J l t))) :=
  normalOriginalSourceTensorQuotientEquiv A B f I J l t P Q e hQ hIJ hf

example :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    letI := originalSubmoduleQuotientModule B (ringHomTensorCarrier A B f P) J
      (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)) (normalOriginalSourceTensorHodge_ideal_smul_le A B f I J l t P Q e hQ hIJ hf)
    letI := idealNormalQuotientModule B J l t
    ((ringHomTensorCarrier A B f P) ⧸ (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype))) ≃ₗ[B ⧸ J] (((l → B) × (t → B)) ⧸ (LinearMap.range (idealNormalInclusion B J l t))) :=
  normalOriginalSourceTensorQuotientResidueEquiv A B f I J l t P Q e hQ hIJ hf

example :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    letI := originalSubmoduleQuotientModule B (ringHomTensorCarrier A B f P) J
      (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)) (normalOriginalSourceTensorHodge_ideal_smul_le A B f I J l t P Q e hQ hIJ hf)
    ((ringHomTensorCarrier A B f P) ⧸ (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype))) ≃ₗ[B ⧸ J] (t → B ⧸ J) :=
  normalOriginalSourceTensorQuotientCoordinates A B f I J l t P Q e hQ hIJ hf

example :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    letI := originalSubmoduleQuotientModule B (ringHomTensorCarrier A B f P) J
      (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)) (normalOriginalSourceTensorHodge_ideal_smul_le A B f I J l t P Q e hQ hIJ hf)
    ∀ v : ringHomTensorCarrier A B f P,
      normalOriginalSourceTensorQuotientCoordinates A B f I J l t P Q e hQ hIJ hf (Submodule.Quotient.mk (p := LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)) v) =
        fun j => Ideal.Quotient.mk J ((normalOriginalSourceBaseChange A B f l t P e v).2 j) :=
  normalOriginalSourceTensorQuotientCoordinates_mk A B f I J l t P Q e hQ hIJ hf

end VasiuICM

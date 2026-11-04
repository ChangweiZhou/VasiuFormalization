import RequestProject.Reuse.NormalOriginalSourceTensorQuotientEquiv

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

def normalOriginalSourceTensorQuotientBasis :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    letI := originalSubmoduleQuotientModule B (ringHomTensorCarrier A B f P) J
      (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)) (normalOriginalSourceTensorHodge_ideal_smul_le A B f I J l t P Q e hQ hIJ hf)
    Module.Basis t (B ⧸ J) ((ringHomTensorCarrier A B f P) ⧸ (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype))) := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  letI := originalSubmoduleQuotientModule B (ringHomTensorCarrier A B f P) J
    (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)) (normalOriginalSourceTensorHodge_ideal_smul_le A B f I J l t P Q e hQ hIJ hf)
  exact (Pi.basisFun (B ⧸ J) t).map
    (normalOriginalSourceTensorQuotientCoordinates A B f I J l t P Q e hQ hIJ hf).symm

theorem normalOriginalSourceTensorQuotient_finite_free :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    letI := originalSubmoduleQuotientModule B (ringHomTensorCarrier A B f P) J
      (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)) (normalOriginalSourceTensorHodge_ideal_smul_le A B f I J l t P Q e hQ hIJ hf)
    Module.Finite (B ⧸ J) ((ringHomTensorCarrier A B f P) ⧸ (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype))) ∧
      Module.Free (B ⧸ J) ((ringHomTensorCarrier A B f P) ⧸ (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype))) := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  letI := originalSubmoduleQuotientModule B (ringHomTensorCarrier A B f P) J
    (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)) (normalOriginalSourceTensorHodge_ideal_smul_le A B f I J l t P Q e hQ hIJ hf)
  exact ⟨Module.Finite.of_basis (normalOriginalSourceTensorQuotientBasis A B f I J l t P Q e hQ hIJ hf),
    Module.Free.of_basis (normalOriginalSourceTensorQuotientBasis A B f I J l t P Q e hQ hIJ hf)⟩

end VasiuICM

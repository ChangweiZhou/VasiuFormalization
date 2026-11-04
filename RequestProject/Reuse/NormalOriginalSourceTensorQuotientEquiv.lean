import RequestProject.Reuse.NormalOriginalSourceTensorHodgeIdealContainment
import RequestProject.Reuse.OriginalSubmoduleQuotientFactor
import RequestProject.Reuse.IdealNormalQuotientAction
import Mathlib.LinearAlgebra.Quotient.Basic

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

def normalOriginalSourceTensorQuotientEquiv :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    ((ringHomTensorCarrier A B f P) ⧸ (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype))) ≃ₗ[B] (((l → B) × (t → B)) ⧸ (LinearMap.range (idealNormalInclusion B J l t))) := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  exact Submodule.Quotient.equiv (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)) (LinearMap.range (idealNormalInclusion B J l t))
    (normalOriginalSourceBaseChange A B f l t P e) (normalOriginalSourceTensorHodge_image A B f I J l t P Q e hQ hIJ hf)

def normalOriginalSourceTensorQuotientResidueEquiv :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    letI := originalSubmoduleQuotientModule B (ringHomTensorCarrier A B f P) J
      (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)) (normalOriginalSourceTensorHodge_ideal_smul_le A B f I J l t P Q e hQ hIJ hf)
    letI := idealNormalQuotientModule B J l t
    ((ringHomTensorCarrier A B f P) ⧸ (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype))) ≃ₗ[B ⧸ J] (((l → B) × (t → B)) ⧸ (LinearMap.range (idealNormalInclusion B J l t))) := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  letI := originalSubmoduleQuotientModule B (ringHomTensorCarrier A B f P) J
    (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)) (normalOriginalSourceTensorHodge_ideal_smul_le A B f I J l t P Q e hQ hIJ hf)
  letI := idealNormalQuotientModule B J l t
  let E := normalOriginalSourceTensorQuotientEquiv A B f I J l t P Q e hQ hIJ hf
  refine { E.toAddEquiv with map_smul' := ?_ }
  intro a x
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  change E (r • x) = r • E x
  exact E.map_smul r x

def normalOriginalSourceTensorQuotientCoordinates :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    letI := originalSubmoduleQuotientModule B (ringHomTensorCarrier A B f P) J
      (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)) (normalOriginalSourceTensorHodge_ideal_smul_le A B f I J l t P Q e hQ hIJ hf)
    ((ringHomTensorCarrier A B f P) ⧸ (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype))) ≃ₗ[B ⧸ J] (t → B ⧸ J) := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  letI := originalSubmoduleQuotientModule B (ringHomTensorCarrier A B f P) J
    (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)) (normalOriginalSourceTensorHodge_ideal_smul_le A B f I J l t P Q e hQ hIJ hf)
  letI := idealNormalQuotientModule B J l t
  exact (normalOriginalSourceTensorQuotientResidueEquiv A B f I J l t P Q e hQ hIJ hf).trans
    (idealNormalQuotientResidueEquiv B J l t)

theorem normalOriginalSourceTensorQuotientCoordinates_mk :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    letI := originalSubmoduleQuotientModule B (ringHomTensorCarrier A B f P) J
      (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)) (normalOriginalSourceTensorHodge_ideal_smul_le A B f I J l t P Q e hQ hIJ hf)
    ∀ v : ringHomTensorCarrier A B f P,
      normalOriginalSourceTensorQuotientCoordinates A B f I J l t P Q e hQ hIJ hf (Submodule.Quotient.mk (p := LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)) v) =
        fun j => Ideal.Quotient.mk J ((normalOriginalSourceBaseChange A B f l t P e v).2 j) := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  letI := originalSubmoduleQuotientModule B (ringHomTensorCarrier A B f P) J
    (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)) (normalOriginalSourceTensorHodge_ideal_smul_le A B f I J l t P Q e hQ hIJ hf)
  intro v
  rfl

end VasiuICM

import RequestProject.Reuse.NormalOriginalSourceTensorHodgeCompatibility
import RequestProject.Reuse.NormalCoordinateMorphismSquares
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

theorem normalOriginalSourceTensor_inverse_normalCoordinates :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)).comap (normalOriginalSourceBaseChange A B f l t P e).symm.toLinearMap =
      LinearMap.range (idealNormalInclusion B J l t) := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  ext v
  change (normalOriginalSourceBaseChange A B f l t P e).symm v ∈
    LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ↔
    v ∈ LinearMap.range (idealNormalInclusion B J l t)
  constructor
  · intro hv
    let q : LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) :=
      ⟨(normalOriginalSourceBaseChange A B f l t P e).symm v, hv⟩
    have hh := (normalOriginalSourceTensorHodgeEquiv A B f I J l t P Q e hQ hIJ hf q).property
    rw [normalOriginalSourceTensorHodgeEquiv_coe] at hh
    simpa only [q, LinearEquiv.apply_symm_apply] using! hh
  · intro hv
    have hh := ((normalOriginalSourceTensorHodgeEquiv A B f I J l t P Q e hQ hIJ hf).symm ⟨v, hv⟩).property
    rw [normalOriginalSourceTensorHodgeEquiv_symm_coe] at hh
    exact hh

theorem normalOriginalSourceTensor_inverse_hodgeEquiv :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    normalCoordinateSubmoduleEquiv B (ringHomTensorCarrier A B f P) J l t
      (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)) (normalOriginalSourceBaseChange A B f l t P e).symm
      (normalOriginalSourceTensor_inverse_normalCoordinates A B f I J l t P Q e hQ hIJ hf) =
      (normalOriginalSourceTensorHodgeEquiv A B f I J l t P Q e hQ hIJ hf).symm := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  ext q
  exact (normalCoordinateSubmoduleEquiv_coe B (ringHomTensorCarrier A B f P) J l t
    (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype))
    (normalOriginalSourceBaseChange A B f l t P e).symm
    (normalOriginalSourceTensor_inverse_normalCoordinates A B f I J l t P Q e hQ hIJ hf) q).trans
      (normalOriginalSourceTensorHodgeEquiv_symm_coe A B f I J l t P Q e hQ hIJ hf q).symm

end VasiuICM

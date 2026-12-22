import RequestProject.Reuse.NormalOriginalSourceTensorHodgeCompatibility
import RequestProject.Reuse.IdealNormalSubmoduleOperators
import Mathlib.RingTheory.Ideal.Operations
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

theorem normalOriginalSourceTensorHodge_ideal_smul_le :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    J • (⊤ : Submodule B (ringHomTensorCarrier A B f P)) ≤
      LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  apply Submodule.smul_le.mpr
  intro a ha v hv
  let z := idealNormalSubmoduleScalarElement B J l t ⟨a, ha⟩
    (normalOriginalSourceBaseChange A B f l t P e v)
  have hz := ((normalOriginalSourceTensorHodgeEquiv A B f I J l t P Q e hQ hIJ hf).symm z).property
  rw [normalOriginalSourceTensorHodgeEquiv_symm_coe A B f I J l t P Q e hQ hIJ hf z] at hz
  change (normalOriginalSourceBaseChange A B f l t P e).symm
    (a • (normalOriginalSourceBaseChange A B f l t P e v)) ∈ LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) at hz
  simpa only [map_smul, LinearEquiv.symm_apply_apply] using! hz

end VasiuICM

import RequestProject.Reuse.NormalOriginalSourceTensorInverseOperatorReadbacks

noncomputable section
namespace VasiuICM
variable (A : Type*) (B : Type*) [CommRing A] [CommRing B] (f : A →+* B)
  (I : Ideal A) (J : Ideal B) (l : Type*) (t : Type*) [Fintype l] [Fintype t]
  (P : Type*) [AddCommGroup P] [Module A P]
  (Q : Submodule A P) (e : ((l → A) × (t → A)) ≃ₗ[A] P)
  (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I l t))
  (hIJ : Ideal.comap f J = I) (hf : Function.Surjective f)
  (τ : B →+* B) (δB : J →ₛₗ[τ] B) (θB : B)
  (U : ((l → A) × (t → A)) ≃ₗ[A] ((l → A) × (t → A)))

example :
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f P
    ∀ v : ((l → B) × (t → B)),
      (normalOriginalSourceBaseChange A B f l t P e).symm
        (idealNormalFrobenius B τ θB l t (finiteCoordinateAutomorphismReduction A B f l t U) v) =
      normalOriginalSourceTensorFrobenius A B f l t P e τ θB U
        ((normalOriginalSourceBaseChange A B f l t P e).symm v) := by
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorTargetModule A B f P
  intro v
  have hread := normalOriginalSourceTensor_inverse_frobenius_readback A B f l t P e τ θB U v
  simpa only [normalOriginalSourceTensorFrobenius, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using hread

example :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    ∀ q : LinearMap.range (idealNormalInclusion B J l t),
      (normalOriginalSourceBaseChange A B f l t P e).symm
        (idealNormalSubmoduleDivided B J τ δB l t (finiteCoordinateAutomorphismReduction A B f l t U) q) =
      normalOriginalSourceTensorDivided A B f I J l t P Q e hQ hIJ hf τ δB U
        (normalCoordinateSubmoduleEquiv B (ringHomTensorCarrier A B f P) J l t
          (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype))
          (normalOriginalSourceBaseChange A B f l t P e).symm
          (normalOriginalSourceTensor_inverse_normalCoordinates A B f I J l t P Q e hQ hIJ hf) q) := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  intro q
  have hread := normalOriginalSourceTensor_inverse_divided_readback A B f I J l t P Q e hQ hIJ hf τ δB U q
  simpa only [normalOriginalSourceTensor_inverse_hodgeEquiv A B f I J l t P Q e hQ hIJ hf,
    normalOriginalSourceTensorDivided, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using hread

end VasiuICM

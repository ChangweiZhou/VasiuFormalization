import RequestProject.Reuse.NormalOriginalSourceTensorOperators
import RequestProject.Reuse.NormalOriginalSourceTensorHodgeCompatibility
import RequestProject.Reuse.IdealNormalSubmoduleOperators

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

variable (τ : B →+* B) (δB : J →ₛₗ[τ] B) (θB : B)
  (U : ((l → A) × (t → A)) ≃ₗ[A] ((l → A) × (t → A)))

include hQ hIJ hf

theorem normalOriginalSourceTensorOperators_ideal_action
    (hθ : ∀ a : J, τ (a : B) = θB * δB a) :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    ∀ (a : J) (v : ringHomTensorCarrier A B f P) (q : LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)),
      (q : ringHomTensorCarrier A B f P) = (a : B) • v →
      normalOriginalSourceTensorDivided A B f I J l t P Q e hQ hIJ hf τ δB U q = δB a • normalOriginalSourceTensorFrobenius A B f l t P e τ θB U v := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  intro a v q hq
  have hscalar : normalOriginalSourceTensorHodgeEquiv A B f I J l t P Q e hQ hIJ hf q =
      idealNormalSubmoduleScalarElement B J l t a (normalOriginalSourceBaseChange A B f l t P e v) := by
    apply Subtype.ext
    rw [normalOriginalSourceTensorHodgeEquiv_coe A B f I J l t P Q e hQ hIJ hf q]
    change normalOriginalSourceBaseChange A B f l t P e (q : ringHomTensorCarrier A B f P) = (a : B) • (normalOriginalSourceBaseChange A B f l t P e v)
    rw [hq, map_smul]
  apply (normalOriginalSourceBaseChange A B f l t P e).injective
  simp only [normalOriginalSourceTensorDivided, normalOriginalSourceTensorFrobenius,
    LinearMap.comp_apply, LinearEquiv.coe_coe, map_smul, LinearEquiv.apply_symm_apply]
  rw [hscalar]
  exact idealNormalSubmoduleDivided_ideal_action B J τ δB θB l t hθ
    (finiteCoordinateAutomorphismReduction A B f l t U) a (normalOriginalSourceBaseChange A B f l t P e v)

end VasiuICM

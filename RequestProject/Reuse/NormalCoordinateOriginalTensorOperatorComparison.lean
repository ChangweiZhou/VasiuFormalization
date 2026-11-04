import RequestProject.Reuse.NormalCoordinateOriginalTensorHodge
import RequestProject.Reuse.NormalOriginalSourceTensorHodgeSemilinearExt

noncomputable section
namespace VasiuICM
universe uA uB uL uT uP
variable (A : Type uA) (B : Type uB) [CommRing A] [CommRing B] (f : A →+* B)
  (I : Ideal A) (J : Ideal B) (l : Type uL) (t : Type uT) [Fintype l] [Fintype t]
  (P : Type uP) [AddCommGroup P] [Module B P]
  (Q : Submodule B P) (e : ((l → B) × (t → B)) ≃ₗ[B] P)
  (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion B J l t))
  (hIJ : Ideal.comap f J = I) (hf : Function.Surjective f)
  (σ : A →+* A) (τ : B →+* B)
  (FA : ((l → A) × (t → A)) →ₛₗ[σ] ((l → A) × (t → A))) (DA : (LinearMap.range (idealNormalInclusion A I l t)) →ₛₗ[σ] ((l → A) × (t → A)))
  (FB : P →ₛₗ[τ] P) (DB : Q →ₛₗ[τ] P)
  (hRF : ∀ v : ((l → A) × (t → A)), normalCoordinateOriginalReduction A B f l t P e (FA v) = FB (normalCoordinateOriginalReduction A B f l t P e v))
  (hRD : ∀ q : (LinearMap.range (idealNormalInclusion A I l t)), normalCoordinateOriginalReduction A B f l t P e (DA q) = DB (normalCoordinateOriginalQReduction A B f I J l t P Q e hQ hIJ q))

include hRF hRD

theorem normalCoordinateOriginalTensorOperators_comparison :
    letI := ringHomTensorAddCommGroup A B f (LinearMap.range (idealNormalInclusion A I l t))
    letI := ringHomTensorAddCommGroup A B f ((l → A) × (t → A))
    letI := ringHomTensorTargetModule A B f (LinearMap.range (idealNormalInclusion A I l t))
    letI := ringHomTensorTargetModule A B f ((l → A) × (t → A))
    ∀ (ops : (ringHomTensorCarrier A B f ((l → A) × (t → A)) →ₛₗ[τ] ringHomTensorCarrier A B f ((l → A) × (t → A))) × ((LinearMap.range (ringHomTensorMap A B f (LinearMap.range (idealNormalInclusion A I l t)) ((l → A) × (t → A)) (LinearMap.range (idealNormalInclusion A I l t)).subtype)) →ₛₗ[τ] ringHomTensorCarrier A B f ((l → A) × (t → A)))),
    ((∀ v : ((l → A) × (t → A)), ops.1 (ringHomTensorTmul A B f ((l → A) × (t → A)) 1 v) =
      ringHomTensorTmul A B f ((l → A) × (t → A)) 1 (FA v)) ∧
     (∀ q : (LinearMap.range (idealNormalInclusion A I l t)), ops.2 (normalOriginalSourceTensorHodgeGenerator A B f ((l → A) × (t → A)) (LinearMap.range (idealNormalInclusion A I l t)) q) = ringHomTensorTmul A B f ((l → A) × (t → A)) 1 (DA q))) →
    (normalCoordinateOriginalBaseChange A B f l t P e).toLinearMap.comp ops.1 = FB.comp (normalCoordinateOriginalBaseChange A B f l t P e).toLinearMap ∧
    (normalCoordinateOriginalBaseChange A B f l t P e).toLinearMap.comp ops.2 = DB.comp (normalCoordinateOriginalTensorHodgeEquiv A B f I J l t P Q e hQ hIJ hf).toLinearMap
 := by
  letI := ringHomTensorAddCommGroup A B f (LinearMap.range (idealNormalInclusion A I l t))
  letI := ringHomTensorAddCommGroup A B f ((l → A) × (t → A))
  letI := ringHomTensorTargetModule A B f (LinearMap.range (idealNormalInclusion A I l t))
  letI := ringHomTensorTargetModule A B f ((l → A) × (t → A))
  intro ops hpure
  constructor
  · apply ringHomTensorSemilinear_ext_tmul_one A B f ((l → A) × (t → A)) P τ
    intro v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [hpure.1, normalCoordinateOriginalBaseChange_tmul, one_smul,
      normalCoordinateOriginalBaseChange_tmul, one_smul, hRF]
  · apply normalOriginalSourceTensorHodgeSemilinear_ext_generator A B f ((l → A) × (t → A)) P τ (LinearMap.range (idealNormalInclusion A I l t))
    intro q
    have hEQ : normalCoordinateOriginalTensorHodgeEquiv A B f I J l t P Q e hQ hIJ hf (normalOriginalSourceTensorHodgeGenerator A B f ((l → A) × (t → A)) (LinearMap.range (idealNormalInclusion A I l t)) q) = normalCoordinateOriginalQReduction A B f I J l t P Q e hQ hIJ q :=
      normalCoordinateOriginalTensorHodgeEquiv_tmul_one A B f I J l t P Q e hQ hIJ hf q
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [hpure.2, normalCoordinateOriginalBaseChange_tmul, one_smul, hEQ, hRD]

end VasiuICM

import RequestProject.Reuse.NormalCoordinateOriginalTensorOperatorComparison

noncomputable section
namespace VasiuICM
variable (A : Type*) (B : Type*) [CommRing A] [CommRing B] (f : A →+* B)
  (I : Ideal A) (J : Ideal B) (l : Type*) (t : Type*) [Fintype l] [Fintype t]
  (P : Type*) [AddCommGroup P] [Module B P]
  (Q : Submodule B P) (e : ((l → B) × (t → B)) ≃ₗ[B] P)
  (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion B J l t))
  (hIJ : Ideal.comap f J = I) (hf : Function.Surjective f)
  (σ : A →+* A) (τ : B →+* B)
  (FA : ((l → A) × (t → A)) →ₛₗ[σ] ((l → A) × (t → A))) (DA : (LinearMap.range (idealNormalInclusion A I l t)) →ₛₗ[σ] ((l → A) × (t → A)))
  (FB : P →ₛₗ[τ] P) (DB : Q →ₛₗ[τ] P)
  (hRF : ∀ v : ((l → A) × (t → A)), normalCoordinateOriginalReduction A B f l t P e (FA v) = FB (normalCoordinateOriginalReduction A B f l t P e v))
  (hRD : ∀ q : (LinearMap.range (idealNormalInclusion A I l t)), normalCoordinateOriginalReduction A B f l t P e (DA q) = DB (normalCoordinateOriginalQReduction A B f I J l t P Q e hQ hIJ q))

example :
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
 :=
  normalCoordinateOriginalTensorOperators_comparison A B f I J l t P Q e hQ hIJ hf σ τ FA DA FB DB hRF hRD

end VasiuICM

import RequestProject.Reuse.NormalCoordinateOriginalTensorHodge

noncomputable section
namespace VasiuICM
variable (A : Type*) (B : Type*) [CommRing A] [CommRing B] (f : A →+* B)
  (I : Ideal A) (J : Ideal B) (l : Type*) (t : Type*) [Fintype l] [Fintype t]
  (P : Type*) [AddCommGroup P] [Module B P]
  (Q : Submodule B P) (e : ((l → B) × (t → B)) ≃ₗ[B] P)
  (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion B J l t))
  (hIJ : Ideal.comap f J = I) (hf : Function.Surjective f)

example :
    letI := ringHomTensorAddCommGroup A B f (LinearMap.range (idealNormalInclusion A I l t))
    letI := ringHomTensorAddCommGroup A B f ((l → A) × (t → A))
    letI := ringHomTensorTargetModule A B f (LinearMap.range (idealNormalInclusion A I l t))
    letI := ringHomTensorTargetModule A B f ((l → A) × (t → A))
    (LinearMap.range (ringHomTensorMap A B f (LinearMap.range (idealNormalInclusion A I l t)) ((l → A) × (t → A)) (LinearMap.range (idealNormalInclusion A I l t)).subtype)).map (normalCoordinateOriginalBaseChange A B f l t P e).toLinearMap = Q :=
  normalCoordinateOriginalTensorHodge_image A B f I J l t P Q e hQ hIJ hf

example :
    letI := ringHomTensorAddCommGroup A B f (LinearMap.range (idealNormalInclusion A I l t))
    letI := ringHomTensorAddCommGroup A B f ((l → A) × (t → A))
    letI := ringHomTensorTargetModule A B f (LinearMap.range (idealNormalInclusion A I l t))
    letI := ringHomTensorTargetModule A B f ((l → A) × (t → A))
    (LinearMap.range (ringHomTensorMap A B f (LinearMap.range (idealNormalInclusion A I l t)) ((l → A) × (t → A)) (LinearMap.range (idealNormalInclusion A I l t)).subtype)) ≃ₗ[B] Q :=
  normalCoordinateOriginalTensorHodgeEquiv A B f I J l t P Q e hQ hIJ hf

example :
    letI := ringHomTensorAddCommGroup A B f (LinearMap.range (idealNormalInclusion A I l t))
    letI := ringHomTensorAddCommGroup A B f ((l → A) × (t → A))
    letI := ringHomTensorTargetModule A B f (LinearMap.range (idealNormalInclusion A I l t))
    letI := ringHomTensorTargetModule A B f ((l → A) × (t → A))
    ∀ q : LinearMap.range (ringHomTensorMap A B f (LinearMap.range (idealNormalInclusion A I l t)) ((l → A) × (t → A)) (LinearMap.range (idealNormalInclusion A I l t)).subtype),
      ((normalCoordinateOriginalTensorHodgeEquiv A B f I J l t P Q e hQ hIJ hf q : Q) : P) =
        normalCoordinateOriginalBaseChange A B f l t P e (q : ringHomTensorCarrier A B f ((l → A) × (t → A))) :=
  normalCoordinateOriginalTensorHodgeEquiv_coe A B f I J l t P Q e hQ hIJ hf

example :
    letI := ringHomTensorAddCommGroup A B f (LinearMap.range (idealNormalInclusion A I l t))
    letI := ringHomTensorAddCommGroup A B f ((l → A) × (t → A))
    letI := ringHomTensorTargetModule A B f (LinearMap.range (idealNormalInclusion A I l t))
    letI := ringHomTensorTargetModule A B f ((l → A) × (t → A))
    ∀ q : (LinearMap.range (idealNormalInclusion A I l t)),
      normalCoordinateOriginalTensorHodgeEquiv A B f I J l t P Q e hQ hIJ hf
        ⟨ringHomTensorTmul A B f ((l → A) × (t → A)) 1 (q:((l → A) × (t → A))),
          ⟨ringHomTensorTmul A B f (LinearMap.range (idealNormalInclusion A I l t)) 1 q, rfl⟩⟩ =
        normalCoordinateOriginalQReduction A B f I J l t P Q e hQ hIJ q :=
  normalCoordinateOriginalTensorHodgeEquiv_tmul_one A B f I J l t P Q e hQ hIJ hf

end VasiuICM

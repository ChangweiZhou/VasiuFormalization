import RequestProject.Reuse.NormalOriginalSourceTensorMorphismToNormal

noncomputable section
namespace VasiuICM
variable (A : Type*) (B : Type*) [CommRing A] [CommRing B] (f : A →+* B)
  (I : Ideal A) (J : Ideal B) (hf : Function.Surjective f) (hIJ : Ideal.comap f J = I)
  (l : Type*) (t : Type*) (l' : Type*) (t' : Type*)
  [Fintype l] [Fintype t] [Fintype l'] [Fintype t']
  (P : Type*) (P' : Type*)
  [AddCommGroup P] [Module A P] [AddCommGroup P'] [Module A P']
  (Q : Submodule A P) (Q' : Submodule A P')
  (e : ((l → A) × (t → A)) ≃ₗ[A] P)
  (e' : ((l' → A) × (t' → A)) ≃ₗ[A] P')
  (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I l t))
  (hQ' : Q'.comap e'.toLinearMap = LinearMap.range (idealNormalInclusion A I l' t'))
  (τ : B →+* B) (δB : J →ₛₗ[τ] B) (θB : B)
  (U : ((l → A) × (t → A)) ≃ₗ[A] ((l → A) × (t → A)))
  (U' : ((l' → A) × (t' → A)) ≃ₗ[A] ((l' → A) × (t' → A)))

example :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorAddCommGroup A B f Q'
    letI := ringHomTensorAddCommGroup A B f P'
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    letI := ringHomTensorTargetModule A B f Q'
    letI := ringHomTensorTargetModule A B f P'
    ∀ (g : (ringHomTensorCarrier A B f P) →ₗ[B] (ringHomTensorCarrier A B f P')) (gq : (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)) →ₗ[B] (LinearMap.range (ringHomTensorMap A B f Q' P' Q'.subtype))),
      (∀ q : (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)), (gq q : (ringHomTensorCarrier A B f P')) = g (q : (ringHomTensorCarrier A B f P))) →
      (∀ q : (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)), g ((normalOriginalSourceTensorDivided A B f I J l t P Q e hQ hIJ hf τ δB U) q) = (normalOriginalSourceTensorDivided A B f I J l' t' P' Q' e' hQ' hIJ hf τ δB U') (gq q)) →
      (∀ v : (ringHomTensorCarrier A B f P), g ((normalOriginalSourceTensorFrobenius A B f l t P e τ θB U) v) = (normalOriginalSourceTensorFrobenius A B f l' t' P' e' τ θB U') (g v)) →
      (∀ q : (LinearMap.range (idealNormalInclusion B J l t)), ((normalCoordinateQMorphism B (ringHomTensorCarrier A B f P) (ringHomTensorCarrier A B f P') J l t l' t' (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)) (LinearMap.range (ringHomTensorMap A B f Q' P' Q'.subtype)) (normalOriginalSourceBaseChange A B f l t P e).symm (normalOriginalSourceBaseChange A B f l' t' P' e').symm (normalOriginalSourceTensor_inverse_normalCoordinates A B f I J l t P Q e hQ hIJ hf) (normalOriginalSourceTensor_inverse_normalCoordinates A B f I J l' t' P' Q' e' hQ' hIJ hf) gq) q : ((l' → B) × (t' → B))) = (normalCoordinateMorphism B (ringHomTensorCarrier A B f P) (ringHomTensorCarrier A B f P') l t l' t' (normalOriginalSourceBaseChange A B f l t P e).symm (normalOriginalSourceBaseChange A B f l' t' P' e').symm g) q) ∧
      (∀ q : (LinearMap.range (idealNormalInclusion B J l t)), (normalCoordinateMorphism B (ringHomTensorCarrier A B f P) (ringHomTensorCarrier A B f P') l t l' t' (normalOriginalSourceBaseChange A B f l t P e).symm (normalOriginalSourceBaseChange A B f l' t' P' e').symm g) ((idealNormalSubmoduleDivided B J τ δB l t (finiteCoordinateAutomorphismReduction A B f l t U)) q) = (idealNormalSubmoduleDivided B J τ δB l' t' (finiteCoordinateAutomorphismReduction A B f l' t' U')) ((normalCoordinateQMorphism B (ringHomTensorCarrier A B f P) (ringHomTensorCarrier A B f P') J l t l' t' (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)) (LinearMap.range (ringHomTensorMap A B f Q' P' Q'.subtype)) (normalOriginalSourceBaseChange A B f l t P e).symm (normalOriginalSourceBaseChange A B f l' t' P' e').symm (normalOriginalSourceTensor_inverse_normalCoordinates A B f I J l t P Q e hQ hIJ hf) (normalOriginalSourceTensor_inverse_normalCoordinates A B f I J l' t' P' Q' e' hQ' hIJ hf) gq) q)) ∧
      (∀ v : ((l → B) × (t → B)), (normalCoordinateMorphism B (ringHomTensorCarrier A B f P) (ringHomTensorCarrier A B f P') l t l' t' (normalOriginalSourceBaseChange A B f l t P e).symm (normalOriginalSourceBaseChange A B f l' t' P' e').symm g) ((idealNormalFrobenius B τ θB l t (finiteCoordinateAutomorphismReduction A B f l t U)) v) = (idealNormalFrobenius B τ θB l' t' (finiteCoordinateAutomorphismReduction A B f l' t' U')) ((normalCoordinateMorphism B (ringHomTensorCarrier A B f P) (ringHomTensorCarrier A B f P') l t l' t' (normalOriginalSourceBaseChange A B f l t P e).symm (normalOriginalSourceBaseChange A B f l' t' P' e').symm g) v)) :=
  normalOriginalSourceTensor_morphism_to_normal_squares A B f I J hf hIJ l t l' t' P P' Q Q' e e' hQ hQ' τ δB θB U U'

end VasiuICM

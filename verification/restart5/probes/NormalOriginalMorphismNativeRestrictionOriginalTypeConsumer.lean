import RequestProject.Reuse.NormalOriginalMorphismNativeRestriction

noncomputable section
namespace VasiuICM
variable (A : Type*) (B : Type*) [CommRing A] [CommRing B] (f : A →+* B)
  (l : Type*) (t : Type*) (l' : Type*) (t' : Type*)
  [Fintype l] [Fintype t] [Fintype l'] [Fintype t']
  (P : Type*) (P' : Type*)
  [AddCommGroup P] [Module A P] [AddCommGroup P'] [Module A P']
  (e : ((l → A) × (t → A)) ≃ₗ[A] P)
  (e' : ((l' → A) × (t' → A)) ≃ₗ[A] P')
  (f0 : ((l → A) × (t → A)) →ₗ[A] ((l' → A) × (t' → A)))

example :
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorAddCommGroup A B f P'
    letI := ringHomTensorTargetModule A B f P
    letI := ringHomTensorTargetModule A B f P'
    ∀ (g : ringHomTensorCarrier A B f P →ₗ[B] ringHomTensorCarrier A B f P'),
      (∀ v : ((l → A) × (t → A)), finiteCoordinateReduction A B f l' t' (f0 v) =
        (normalCoordinateMorphism B (ringHomTensorCarrier A B f P) (ringHomTensorCarrier A B f P') l t l' t' (normalOriginalSourceBaseChange A B f l t P e).symm (normalOriginalSourceBaseChange A B f l' t' P' e').symm g) (finiteCoordinateReduction A B f l t v)) →
      ringHomTensorMap A B f P P' (normalOriginalMorphism A P P' l t l' t' e e' f0) = g :=
  normalOriginalMorphism_tensorMap_eq_of_normal_reduction A B f l t l' t' P P' e e' f0

variable (I : Ideal A) (Q : Submodule A P) (Q' : Submodule A P')
  (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I l t))
  (hQ' : Q'.comap e'.toLinearMap = LinearMap.range (idealNormalInclusion A I l' t'))
  (fq0 : (LinearMap.range (idealNormalInclusion A I l t)) →ₗ[A]
    (LinearMap.range (idealNormalInclusion A I l' t')))

example
    (hcoe : ∀ q : LinearMap.range (idealNormalInclusion A I l t),
      (fq0 q : ((l' → A) × (t' → A))) = f0 (q : ((l → A) × (t → A)))) :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorAddCommGroup A B f Q'
    letI := ringHomTensorAddCommGroup A B f P'
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    letI := ringHomTensorTargetModule A B f Q'
    letI := ringHomTensorTargetModule A B f P'
    ∀ (g : ringHomTensorCarrier A B f P →ₗ[B] ringHomTensorCarrier A B f P')
      (gq : (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)) →ₗ[B]
        (LinearMap.range (ringHomTensorMap A B f Q' P' Q'.subtype))),
      (∀ v : ((l → A) × (t → A)), finiteCoordinateReduction A B f l' t' (f0 v) =
        (normalCoordinateMorphism B (ringHomTensorCarrier A B f P) (ringHomTensorCarrier A B f P') l t l' t' (normalOriginalSourceBaseChange A B f l t P e).symm (normalOriginalSourceBaseChange A B f l' t' P' e').symm g) (finiteCoordinateReduction A B f l t v)) →
      (∀ q : LinearMap.range (ringHomTensorMap A B f Q P Q.subtype),
        (gq q : ringHomTensorCarrier A B f P') = g (q : ringHomTensorCarrier A B f P)) →
      ∃ hu : ∀ q : Q, (normalOriginalMorphism A P P' l t l' t' e e' f0) (q:P) ∈ Q',
        (∀ q : Q, ((normalOriginalQMorphism A P P' I l t l' t' Q Q' e e' hQ hQ' fq0) q : P') = (normalOriginalMorphism A P P' l t l' t' e e' f0) (q:P)) ∧
        ringHomTensorMap A B f P P' (normalOriginalMorphism A P P' l t l' t' e e' f0) = g ∧
        normalOriginalSourceTensorHodgeMorphism A B f P P' Q Q' (normalOriginalMorphism A P P' l t l' t' e e' f0) hu = gq :=
  normalOriginalMorphism_native_restriction_of_normal_reduction A B f l t l' t' P P' e e' f0 I Q Q' hQ hQ' fq0 hcoe

end VasiuICM

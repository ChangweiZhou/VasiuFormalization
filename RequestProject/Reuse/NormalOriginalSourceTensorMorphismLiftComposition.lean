import RequestProject.Reuse.NormalOriginalSourceTensorMorphismToNormal

noncomputable section
namespace VasiuICM
universe uA uB uL uT uL2 uT2 uP uP2
variable (A : Type uA) (B : Type uB) [CommRing A] [CommRing B] (f : A →+* B)
  (I : Ideal A) (J : Ideal B) (hf : Function.Surjective f) (hIJ : Ideal.comap f J = I)
  (l : Type uL) (t : Type uT) (l' : Type uL2) (t' : Type uT2)
  [Fintype l] [Fintype t] [Fintype l'] [Fintype t']
  (P : Type uP) (P' : Type uP2)
  [AddCommGroup P] [Module A P] [AddCommGroup P'] [Module A P']
  (Q : Submodule A P) (Q' : Submodule A P')
  (e : ((l → A) × (t → A)) ≃ₗ[A] P)
  (e' : ((l' → A) × (t' → A)) ≃ₗ[A] P')
  (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I l t))
  (hQ' : Q'.comap e'.toLinearMap = LinearMap.range (idealNormalInclusion A I l' t'))
  (σ : A →+* A) (τ : B →+* B) (δA : I →ₛₗ[σ] A) (δB : J →ₛₗ[τ] B)
  (θA : A) (θB : B)

theorem normalOriginalSourceTensor_existsUnique_morphism_lift_of_normal
    (hlift : ∀ (V : ((l → A) × (t → A)) ≃ₗ[A] ((l → A) × (t → A))) (V' : ((l' → A) × (t' → A)) ≃ₗ[A] ((l' → A) × (t' → A)))
      (g0 : ((l → B) × (t → B)) →ₗ[B] ((l' → B) × (t' → B))) (gq0 : (LinearMap.range (idealNormalInclusion B J l t)) →ₗ[B] (LinearMap.range (idealNormalInclusion B J l' t'))),
      (∀ q : (LinearMap.range (idealNormalInclusion B J l t)), (gq0 q : ((l' → B) × (t' → B))) = g0 (q : ((l → B) × (t → B)))) →
      (∀ q : (LinearMap.range (idealNormalInclusion B J l t)),
        g0 (idealNormalSubmoduleDivided B J τ δB l t (finiteCoordinateAutomorphismReduction A B f l t V) q) =
        idealNormalSubmoduleDivided B J τ δB l' t' (finiteCoordinateAutomorphismReduction A B f l' t' V') (gq0 q)) →
      (∀ v : ((l → B) × (t → B)),
        g0 (idealNormalFrobenius B τ θB l t (finiteCoordinateAutomorphismReduction A B f l t V) v) =
        idealNormalFrobenius B τ θB l' t' (finiteCoordinateAutomorphismReduction A B f l' t' V') (g0 v)) →
      ∃! fg : (((l → A) × (t → A)) →ₗ[A] ((l' → A) × (t' → A))) × ((LinearMap.range (idealNormalInclusion A I l t)) →ₗ[A] (LinearMap.range (idealNormalInclusion A I l' t'))),
        (∀ q : (LinearMap.range (idealNormalInclusion A I l t)), (fg.2 q : ((l' → A) × (t' → A))) = fg.1 (q:((l → A) × (t → A)))) ∧
        fg.1.comp (idealNormalSubmoduleDivided A I σ δA l t V) =
          (idealNormalSubmoduleDivided A I σ δA l' t' V').comp fg.2 ∧
        fg.1.comp (idealNormalFrobenius A σ θA l t V) =
          (idealNormalFrobenius A σ θA l' t' V').comp fg.1 ∧
        (∀ v : ((l → A) × (t → A)), finiteCoordinateReduction A B f l' t' (fg.1 v) =
          g0 (finiteCoordinateReduction A B f l t v)) ∧
        (∀ q : (LinearMap.range (idealNormalInclusion A I l t)), idealNormalSubmoduleReduction A B f I J l' t' hIJ (fg.2 q) =
          gq0 (idealNormalSubmoduleReduction A B f I J l t hIJ q)))
    (U : ((l → A) × (t → A)) ≃ₗ[A] ((l → A) × (t → A))) (U' : ((l' → A) × (t' → A)) ≃ₗ[A] ((l' → A) × (t' → A))) :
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
      (∀ q : LinearMap.range (ringHomTensorMap A B f Q P Q.subtype),
        (gq q : ringHomTensorCarrier A B f P') = g (q : ringHomTensorCarrier A B f P)) →
      (∀ q : LinearMap.range (ringHomTensorMap A B f Q P Q.subtype),
        g (normalOriginalSourceTensorDivided A B f I J l t P Q e hQ hIJ hf τ δB U q) =
        normalOriginalSourceTensorDivided A B f I J l' t' P' Q' e' hQ' hIJ hf τ δB U' (gq q)) →
      (∀ v : ringHomTensorCarrier A B f P,
        g (normalOriginalSourceTensorFrobenius A B f l t P e τ θB U v) =
        normalOriginalSourceTensorFrobenius A B f l' t' P' e' τ θB U' (g v)) →
      let g0 := normalCoordinateMorphism B (ringHomTensorCarrier A B f P)
        (ringHomTensorCarrier A B f P') l t l' t'
        (normalOriginalSourceBaseChange A B f l t P e).symm
        (normalOriginalSourceBaseChange A B f l' t' P' e').symm g
      let gq0 := normalCoordinateQMorphism B (ringHomTensorCarrier A B f P)
        (ringHomTensorCarrier A B f P') J l t l' t'
        (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype))
        (LinearMap.range (ringHomTensorMap A B f Q' P' Q'.subtype))
        (normalOriginalSourceBaseChange A B f l t P e).symm
        (normalOriginalSourceBaseChange A B f l' t' P' e').symm
        (normalOriginalSourceTensor_inverse_normalCoordinates A B f I J l t P Q e hQ hIJ hf)
        (normalOriginalSourceTensor_inverse_normalCoordinates A B f I J l' t' P' Q' e' hQ' hIJ hf) gq
      let C := ((l → A) × (t → A))
      let C' := ((l' → A) × (t' → A))
      let Q0 := LinearMap.range (idealNormalInclusion A I l t)
      let Q0' := LinearMap.range (idealNormalInclusion A I l' t')
      ∃! fg : (C →ₗ[A] C') × (Q0 →ₗ[A] Q0'),
        (∀ q : Q0, (fg.2 q : C') = fg.1 (q:C)) ∧
        fg.1.comp (idealNormalSubmoduleDivided A I σ δA l t U) =
          (idealNormalSubmoduleDivided A I σ δA l' t' U').comp fg.2 ∧
        fg.1.comp (idealNormalFrobenius A σ θA l t U) =
          (idealNormalFrobenius A σ θA l' t' U').comp fg.1 ∧
        (∀ v : C, finiteCoordinateReduction A B f l' t' (fg.1 v) =
          g0 (finiteCoordinateReduction A B f l t v)) ∧
        (∀ q : Q0, idealNormalSubmoduleReduction A B f I J l' t' hIJ (fg.2 q) =
          gq0 (idealNormalSubmoduleReduction A B f I J l t hIJ q)) := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorAddCommGroup A B f Q'
  letI := ringHomTensorAddCommGroup A B f P'
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  letI := ringHomTensorTargetModule A B f Q'
  letI := ringHomTensorTargetModule A B f P'
  intro g gq hg hgD hgF g0 gq0 C C' Q0 Q0'
  have hnormal := normalOriginalSourceTensor_morphism_to_normal_squares
    A B f I J hf hIJ l t l' t' P P' Q Q' e e' hQ hQ' τ δB θB U U'
    g gq hg hgD hgF
  exact hlift U U' g0 gq0 hnormal.1 hnormal.2.1 hnormal.2.2

end VasiuICM

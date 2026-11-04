import RequestProject.Reuse.NormalOriginalSourceTensorOriginalMorphismLiftComposition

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
  (σ : A →+* A) (τ : B →+* B) (δA : I →ₛₗ[σ] A) (δB : J →ₛₗ[τ] B)
  (θA : A) (θB : B)

example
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
    ∀ (D : Q →ₛₗ[σ] P) (F : P →ₛₗ[σ] P)
      (D' : Q' →ₛₗ[σ] P') (F' : P' →ₛₗ[σ] P')
      (heD : ∀ q, e (idealNormalSubmoduleDivided A I σ δA l t U q) =
        D (normalCoordinateSubmoduleEquiv A P I l t Q e hQ q))
      (heF : ∀ v, e (idealNormalFrobenius A σ θA l t U v) = F (e v))
      (heD' : ∀ q, e' (idealNormalSubmoduleDivided A I σ δA l' t' U' q) =
        D' (normalCoordinateSubmoduleEquiv A P' I l' t' Q' e' hQ' q))
      (heF' : ∀ v, e' (idealNormalFrobenius A σ θA l' t' U' v) = F' (e' v)),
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
      ∃! uv : (P →ₗ[A] P') × (Q →ₗ[A] Q'),
        (∀ q : Q, (uv.2 q : P') = uv.1 (q:P)) ∧
        (∀ q : Q, uv.1 (D q) = D' (uv.2 q)) ∧
        (∀ v : P, uv.1 (F v) = F' (uv.1 v)) ∧
        ringHomTensorMap A B f P P' uv.1 = g ∧
        ∃ hu : ∀ q : Q, uv.1 (q:P) ∈ Q',
          normalOriginalSourceTensorHodgeMorphism A B f P P' Q Q' uv.1 hu = gq :=
  normalOriginalSourceTensor_existsUnique_original_morphism_lift_of_normal A B f I J hf hIJ l t l' t' P P' Q Q' e e' hQ hQ' σ τ δA δB θA θB hlift U U'

end VasiuICM

import RequestProject.Reuse.NormalOriginalSourceTensorMorphismLiftComposition
import RequestProject.Reuse.NormalOriginalMorphismNativeRestriction
import RequestProject.Reuse.NormalCoordinateMorphismSquares
import RequestProject.Reuse.NormalCoordinateMorphismPairInjectivity
import RequestProject.Reuse.NormalOriginalSourceTensorReverseReduction
import RequestProject.Reuse.IdealNormalMorphismQReduction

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

theorem normalOriginalSourceTensor_existsUnique_original_morphism_lift_of_normal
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
          normalOriginalSourceTensorHodgeMorphism A B f P P' Q Q' uv.1 hu = gq := by
    intro D F D' F' heD heF heD' heF'
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorAddCommGroup A B f Q'
    letI := ringHomTensorAddCommGroup A B f P'
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    letI := ringHomTensorTargetModule A B f Q'
    letI := ringHomTensorTargetModule A B f P'
    intro g gq hg hgD hgF
    obtain ⟨fg, hfg, huniq⟩ := normalOriginalSourceTensor_existsUnique_morphism_lift_of_normal
      A B f I J hf hIJ l t l' t' P P' Q Q' e e' hQ hQ' σ τ δA δB θA θB
      hlift U U' g gq hg hgD hgF
    rcases hfg with ⟨hc, hD, hF, hr, hqr⟩
    let u := normalOriginalMorphism A P P' l t l' t' e e' fg.1
    let uq := normalOriginalQMorphism A P P' I l t l' t' Q Q' e e' hQ hQ' fg.2
    obtain ⟨hu, hcoe, hmap, hqmap⟩ :=
      normalOriginalMorphism_native_restriction_of_normal_reduction
        A B f l t l' t' P P' e e' fg.1 I Q Q' hQ hQ' fg.2 hc g gq hr hg
    have hdu : ∀ q : Q, u (D q) = D' (uq q) := by
      intro q
      exact normalOriginalMorphism_divided_square A P P' I l t l' t' Q Q' e e' hQ hQ' σ
        (idealNormalSubmoduleDivided A I σ δA l t U)
        (idealNormalSubmoduleDivided A I σ δA l' t' U') D D' heD heD'
        fg.1 fg.2 (fun q => LinearMap.congr_fun hD q) q
    have hfu : ∀ v : P, u (F v) = F' (u v) := by
      intro v
      exact normalOriginalMorphism_frobenius_square A P P' l t l' t' e e' σ
        (idealNormalFrobenius A σ θA l t U)
        (idealNormalFrobenius A σ θA l' t' U') F F' heF heF'
        fg.1 (fun v => LinearMap.congr_fun hF v) v
    refine ⟨(u, uq), ⟨hcoe, hdu, hfu, hmap, hu, hqmap⟩, ?_⟩
    intro uv huv
    rcases huv with ⟨hcuv, hDuv, hFuv, hmuv, hquv⟩
    let u0 := normalCoordinateMorphism A P P' l t l' t' e e' uv.1
    let uq0 := normalCoordinateQMorphism A P P' I l t l' t' Q Q' e e' hQ hQ' uv.2
    have hc0 := normalCoordinateQMorphism_coe A P P' I l t l' t' Q Q' e e' hQ hQ' uv.1 uv.2 hcuv
    have hD0 : u0.comp (idealNormalSubmoduleDivided A I σ δA l t U) =
        (idealNormalSubmoduleDivided A I σ δA l' t' U').comp uq0 := by
      apply LinearMap.ext
      intro q
      exact normalCoordinateMorphism_divided_square A P P' I l t l' t' Q Q' e e' hQ hQ' σ
        (idealNormalSubmoduleDivided A I σ δA l t U)
        (idealNormalSubmoduleDivided A I σ δA l' t' U') D D' heD heD'
        uv.1 uv.2 hDuv q
    have hF0 : u0.comp (idealNormalFrobenius A σ θA l t U) =
        (idealNormalFrobenius A σ θA l' t' U').comp u0 := by
      apply LinearMap.ext
      intro v
      exact normalCoordinateMorphism_frobenius_square A P P' l t l' t' e e' σ
        (idealNormalFrobenius A σ θA l t U)
        (idealNormalFrobenius A σ θA l' t' U') F F' heF heF'
        uv.1 hFuv v
    have hr0 := normalOriginalSourceTensor_normal_reduction_of_map_eq
      A B f l t l' t' P P' e e' uv.1 g hmuv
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
    have hdown := normalOriginalSourceTensor_morphism_to_normal_squares
      A B f I J hf hIJ l t l' t' P P' Q Q' e e' hQ hQ' τ δB θB U U'
      g gq hg hgD hgF
    have hqr0 := idealNormalMorphism_q_reduction A B f I J l t l' t' hIJ
      u0 uq0 g0 gq0 hc0 hdown.1 hr0
    have hpair : (u0, uq0) = fg := by
      apply huniq
      refine ⟨hc0, hD0, hF0, hr0, ?_⟩
      intro q
      apply idealNormalMorphism_q_reduction A B f I J l t l' t' hIJ u0 uq0
      · exact hc0
      · exact hdown.1
      · exact hr0
    have hnormal := And.intro (congrArg Prod.fst hpair) (congrArg Prod.snd hpair)
    apply normalCoordinateMorphismPair_injective A P P' I l t l' t' Q Q' e e' hQ hQ'
    apply Prod.ext
    · have hback : normalCoordinateMorphism A P P' l t l' t' e e' u = fg.1 := by
        apply LinearMap.ext
        intro v
        simp only [u, normalCoordinateMorphism, normalOriginalMorphism,
          LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
      exact hnormal.1.trans hback.symm
    · have hback : normalCoordinateQMorphism A P P' I l t l' t' Q Q' e e' hQ hQ' uq = fg.2 := by
        apply LinearMap.ext
        intro q
        simp only [uq, normalCoordinateQMorphism, normalOriginalQMorphism,
          LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
      exact hnormal.2.trans hback.symm

end VasiuICM

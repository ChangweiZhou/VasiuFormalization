import RequestProject.Reuse.NormalOriginalSourceTensorInverseOperatorReadbacks
import RequestProject.Reuse.NormalCoordinateMorphismSquares

-- Mathlib v4.31: elaborating these tensor coordinates needs a deeper recursion limit.
set_option maxRecDepth 4000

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
  (τ : B →+* B) (δB : J →ₛₗ[τ] B) (θB : B)
  (U : ((l → A) × (t → A)) ≃ₗ[A] ((l → A) × (t → A)))
  (U' : ((l' → A) × (t' → A)) ≃ₗ[A] ((l' → A) × (t' → A)))

theorem normalOriginalSourceTensor_morphism_to_normal_squares :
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
      (∀ v : ((l → B) × (t → B)), (normalCoordinateMorphism B (ringHomTensorCarrier A B f P) (ringHomTensorCarrier A B f P') l t l' t' (normalOriginalSourceBaseChange A B f l t P e).symm (normalOriginalSourceBaseChange A B f l' t' P' e').symm g) ((idealNormalFrobenius B τ θB l t (finiteCoordinateAutomorphismReduction A B f l t U)) v) = (idealNormalFrobenius B τ θB l' t' (finiteCoordinateAutomorphismReduction A B f l' t' U')) ((normalCoordinateMorphism B (ringHomTensorCarrier A B f P) (ringHomTensorCarrier A B f P') l t l' t' (normalOriginalSourceBaseChange A B f l t P e).symm (normalOriginalSourceBaseChange A B f l' t' P' e').symm g) v)) := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorAddCommGroup A B f Q'
  letI := ringHomTensorAddCommGroup A B f P'
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  letI := ringHomTensorTargetModule A B f Q'
  letI := ringHomTensorTargetModule A B f P'
  intro g gq hg hgD hgF
  refine ⟨?_, ?_, ?_⟩
  · exact normalCoordinateQMorphism_coe B (ringHomTensorCarrier A B f P) (ringHomTensorCarrier A B f P') J l t l' t' (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)) (LinearMap.range (ringHomTensorMap A B f Q' P' Q'.subtype)) (normalOriginalSourceBaseChange A B f l t P e).symm (normalOriginalSourceBaseChange A B f l' t' P' e').symm (normalOriginalSourceTensor_inverse_normalCoordinates A B f I J l t P Q e hQ hIJ hf) (normalOriginalSourceTensor_inverse_normalCoordinates A B f I J l' t' P' Q' e' hQ' hIJ hf) g gq hg
  · intro q
    apply (normalOriginalSourceBaseChange A B f l' t' P' e').symm.injective
    rw [normalCoordinateMorphism_readback B
      (ringHomTensorCarrier A B f P) (ringHomTensorCarrier A B f P') l t l' t'
      (normalOriginalSourceBaseChange A B f l t P e).symm
      (normalOriginalSourceBaseChange A B f l' t' P' e').symm g]
    rw [normalOriginalSourceTensor_inverse_divided_readback A B f I J l t P Q e hQ hIJ hf τ δB U]
    rw [hgD]
    rw [normalOriginalSourceTensor_inverse_divided_readback A B f I J l' t' P' Q' e' hQ' hIJ hf τ δB U']
    rw [normalCoordinateQMorphism_readback B
      (ringHomTensorCarrier A B f P) (ringHomTensorCarrier A B f P') J l t l' t'
      (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype))
      (LinearMap.range (ringHomTensorMap A B f Q' P' Q'.subtype))
      (normalOriginalSourceBaseChange A B f l t P e).symm
      (normalOriginalSourceBaseChange A B f l' t' P' e').symm
      (normalOriginalSourceTensor_inverse_normalCoordinates A B f I J l t P Q e hQ hIJ hf)
      (normalOriginalSourceTensor_inverse_normalCoordinates A B f I J l' t' P' Q' e' hQ' hIJ hf) gq]
  · exact normalCoordinateMorphism_frobenius_square B (ringHomTensorCarrier A B f P) (ringHomTensorCarrier A B f P') l t l' t' (normalOriginalSourceBaseChange A B f l t P e).symm (normalOriginalSourceBaseChange A B f l' t' P' e').symm τ
      (idealNormalFrobenius B τ θB l t (finiteCoordinateAutomorphismReduction A B f l t U)) (idealNormalFrobenius B τ θB l' t' (finiteCoordinateAutomorphismReduction A B f l' t' U')) (normalOriginalSourceTensorFrobenius A B f l t P e τ θB U) (normalOriginalSourceTensorFrobenius A B f l' t' P' e' τ θB U')
      (by
        intro v
        have hread := normalOriginalSourceTensor_inverse_frobenius_readback A B f l t P e τ θB U v
        simpa only [normalOriginalSourceTensorFrobenius, LinearMap.comp_apply,
          LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using hread)
      (by
        intro v
        have hread := normalOriginalSourceTensor_inverse_frobenius_readback A B f l' t' P' e' τ θB U' v
        simpa only [normalOriginalSourceTensorFrobenius, LinearMap.comp_apply,
          LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using hread)
      g hgF

end VasiuICM

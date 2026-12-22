import RequestProject.Vasiu.OriginalPrescribedDrinfeldNativeCoefficientSections
import RequestProject.Vasiu.OriginalPrescribedDrinfeldNativeSectionMultiples

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Literal coefficient transport of the actual multiplied original markings.
The index relation is isolated here; original-stage arithmetic supplies it. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic
variable (R : Type) [CommRing R]
  {i j : UnitDrinfeldLevel R} (hij : i ≤ j) (hthree : 3 ∣ i.val)
  (D : OriginalPrescribedDrinfeldAlgebra R i) (E : OriginalPrescribedDrinfeldAlgebra R j)

theorem originalStageNativeCoefficient_multiple
    (P : SchemeHomOver D.baseMap (universalAbelianScheme R).hom)
    (Q : SchemeHomOver E.baseMap (universalAbelianScheme R).hom)
    (hPQ : originalPrescribedDrinfeldTransitionMap R hij hthree D E ≫ P.val =
      ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
        E.baseMap (j.val/i.val) Q).val)
    (k t : ℕ) (hkt : (j.val/i.val)*k = t) :
    originalStageNativeCoefficientSection R hij hthree D E
      ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul D.baseMap k P) =
    (projectiveCommGroupScheme (originalStageNativeCurve R E)).toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) t (originalStageNativeSection R E Q) := by
  apply originalStageNativeSection_ext R E
  rw [originalStageNativeCoefficientSection_projection,originalStageNativeSection_nsmul_projection]
  rw [CommGroupSchemeOver.native_nsmul_val,CommGroupSchemeOver.native_nsmul_val,
    ← Category.assoc,hPQ,CommGroupSchemeOver.native_nsmul_val,Category.assoc,
    ← CommGroupSchemeOver.mulByN_mul,hkt]

theorem originalStageNativeCoefficient_nativeMultiple
    (P : SchemeHomOver D.baseMap (universalAbelianScheme R).hom)
    (Q : SchemeHomOver E.baseMap (universalAbelianScheme R).hom)
    (hPQ : originalPrescribedDrinfeldTransitionMap R hij hthree D E ≫ P.val =
      ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
        E.baseMap (j.val/i.val) Q).val)
    (k t : ℕ) (hkt : (j.val/i.val)*k = t) :
    nativeCurveIdentitySectionEquiv
      ((originalStageNativeCurve R D).map (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom)
      (originalStageNativeCurve R E) (originalStageNativeCurve_transition R hij hthree D E)
      (cyclicCoefficientSection (originalStageNativeCurve R D)
        (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom
        ((projectiveCommGroupScheme (originalStageNativeCurve R D)).toAnthropicRelativeGroupLaw.nsmul
          (𝟙 _) k (originalStageNativeSection R D P))) =
    (projectiveCommGroupScheme (originalStageNativeCurve R E)).toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) t (originalStageNativeSection R E Q) := by
  rw [← originalStageNativeSection_nsmul]
  exact originalStageNativeCoefficient_multiple R hij hthree D E P Q hPQ k t hkt

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageNativeCoefficient_multiple
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageNativeCoefficient_nativeMultiple

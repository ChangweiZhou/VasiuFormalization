import RequestProject.Vasiu.OriginalPrescribedDrinfeldNativeCoefficientMultiples
import RequestProject.Vasiu.NativeSectionNestedMultiple

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual higher target-image source labels under the original coefficient
transition: A and [d]B, with the exact higher-to-lower multiplier. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic
variable (R : Type) [CommRing R]
  {i j : UnitDrinfeldLevel R} (hij : i ≤ j) (hthree : 3 ∣ i.val)
  (D : OriginalPrescribedDrinfeldAlgebra R i) (E : OriginalPrescribedDrinfeldAlgebra R j)

theorem originalStageCyclicCoefficient_higherFirst :
    nativeCurveIdentitySectionEquiv
      ((originalStageNativeCurve R D).map (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom)
      (originalStageNativeCurve R E) (originalStageNativeCurve_transition R hij hthree D E)
      (cyclicCoefficientSection (originalStageNativeCurve R D)
        (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom
        (originalStageNativeFirst R D)) =
    (projectiveCommGroupScheme (originalStageNativeCurve R E)).toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) (j.val/i.val) (originalStageNativeFirst R E) :=
  (originalStageNativeCoefficientSection_eq R hij hthree D E D.first).trans
    (originalStageTransition_first R hij hthree D E)

theorem originalStageCyclicCoefficient_higherSecond (d : ℕ) :
    nativeCurveIdentitySectionEquiv
      ((originalStageNativeCurve R D).map (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom)
      (originalStageNativeCurve R E) (originalStageNativeCurve_transition R hij hthree D E)
      (cyclicCoefficientSection (originalStageNativeCurve R D)
        (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom
        ((projectiveCommGroupScheme (originalStageNativeCurve R D)).toAnthropicRelativeGroupLaw.nsmul
          (𝟙 _) d (originalStageNativeSecond R D))) =
    (projectiveCommGroupScheme (originalStageNativeCurve R E)).toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) (j.val/i.val)
      ((projectiveCommGroupScheme (originalStageNativeCurve R E)).toAnthropicRelativeGroupLaw.nsmul
        (𝟙 _) d (originalStageNativeSecond R E)) := by
  simpa only [CommGroupSchemeOver.native_nsmul_nested_product] using!
    (originalStageNativeCoefficient_nativeMultiple R hij hthree D E D.second E.second
      (originalPrescribedDrinfeldTransitionMap_second R hij hthree D E)
      d ((j.val/i.val)*d) rfl)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageCyclicCoefficient_higherFirst
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageCyclicCoefficient_higherSecond

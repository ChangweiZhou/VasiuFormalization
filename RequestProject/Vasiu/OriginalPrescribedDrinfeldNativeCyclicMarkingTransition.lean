import RequestProject.Vasiu.OriginalPrescribedDrinfeldNativeCoefficientMultiples
import RequestProject.Vasiu.CyclicOriginalStageIndexArithmetic

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual d*3 source pair and cyclic kernel generators agree under the
original coefficient transition d*(3*N) to d*(3*M). No marking equality is
supplied; both arise from the original full-level transition readbacks. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic
variable (R : Type) [CommRing R]
  {i j : UnitDrinfeldLevel R} (hij : i ≤ j) (hthree : 3 ∣ i.val)
  (D : OriginalPrescribedDrinfeldAlgebra R i) (E : OriginalPrescribedDrinfeldAlgebra R j)
  (d N M : ℕ) (hd : 0 < d) (hi : i.val = d*(3*N)) (hj : j.val = d*(3*M))

include d hd hi hj

theorem originalStageCyclicCoefficient_lowerThreeFirst :
    nativeCurveIdentitySectionEquiv
      ((originalStageNativeCurve R D).map (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom)
      (originalStageNativeCurve R E) (originalStageNativeCurve_transition R hij hthree D E)
      (cyclicCoefficientSection (originalStageNativeCurve R D)
        (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom
        ((projectiveCommGroupScheme (originalStageNativeCurve R D)).toAnthropicRelativeGroupLaw.nsmul
          (𝟙 _) N (originalStageNativeFirst R D))) =
    (projectiveCommGroupScheme (originalStageNativeCurve R E)).toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) M (originalStageNativeFirst R E) :=
  originalStageNativeCoefficient_nativeMultiple R hij hthree D E D.first E.first
    (originalPrescribedDrinfeldTransitionMap_first R hij hthree D E) N M
    (cyclicOriginalStage_quotient_mul i.val j.val d N M hd hij hi hj)

theorem originalStageCyclicCoefficient_lowerThreeSecond :
    nativeCurveIdentitySectionEquiv
      ((originalStageNativeCurve R D).map (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom)
      (originalStageNativeCurve R E) (originalStageNativeCurve_transition R hij hthree D E)
      (cyclicCoefficientSection (originalStageNativeCurve R D)
        (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom
        ((projectiveCommGroupScheme (originalStageNativeCurve R D)).toAnthropicRelativeGroupLaw.nsmul
          (𝟙 _) N (originalStageNativeSecond R D))) =
    (projectiveCommGroupScheme (originalStageNativeCurve R E)).toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) M (originalStageNativeSecond R E) :=
  originalStageNativeCoefficient_nativeMultiple R hij hthree D E D.second E.second
    (originalPrescribedDrinfeldTransitionMap_second R hij hthree D E) N M
    (cyclicOriginalStage_quotient_mul i.val j.val d N M hd hij hi hj)

theorem originalStageCyclicCoefficient_kernelFirst :
    nativeCurveIdentitySectionEquiv
      ((originalStageNativeCurve R D).map (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom)
      (originalStageNativeCurve R E) (originalStageNativeCurve_transition R hij hthree D E)
      (cyclicCoefficientSection (originalStageNativeCurve R D)
        (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom
        ((projectiveCommGroupScheme (originalStageNativeCurve R D)).toAnthropicRelativeGroupLaw.nsmul
          (𝟙 _) (3*N) (originalStageNativeFirst R D))) =
    (projectiveCommGroupScheme (originalStageNativeCurve R E)).toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) (3*M) (originalStageNativeFirst R E) :=
  originalStageNativeCoefficient_nativeMultiple R hij hthree D E D.first E.first
    (originalPrescribedDrinfeldTransitionMap_first R hij hthree D E) (3*N) (3*M)
    (cyclicOriginalStage_quotient_mul_three i.val j.val d N M hd hij hi hj)

theorem originalStageCyclicCoefficient_kernelSecond :
    nativeCurveIdentitySectionEquiv
      ((originalStageNativeCurve R D).map (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom)
      (originalStageNativeCurve R E) (originalStageNativeCurve_transition R hij hthree D E)
      (cyclicCoefficientSection (originalStageNativeCurve R D)
        (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom
        ((projectiveCommGroupScheme (originalStageNativeCurve R D)).toAnthropicRelativeGroupLaw.nsmul
          (𝟙 _) (3*N) (originalStageNativeSecond R D))) =
    (projectiveCommGroupScheme (originalStageNativeCurve R E)).toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) (3*M) (originalStageNativeSecond R E) :=
  originalStageNativeCoefficient_nativeMultiple R hij hthree D E D.second E.second
    (originalPrescribedDrinfeldTransitionMap_second R hij hthree D E) (3*N) (3*M)
    (cyclicOriginalStage_quotient_mul_three i.val j.val d N M hd hij hi hj)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageCyclicCoefficient_lowerThreeFirst
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageCyclicCoefficient_lowerThreeSecond
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageCyclicCoefficient_kernelFirst
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageCyclicCoefficient_kernelSecond

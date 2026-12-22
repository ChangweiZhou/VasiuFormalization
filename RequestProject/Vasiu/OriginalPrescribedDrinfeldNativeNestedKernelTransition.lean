import RequestProject.Vasiu.OriginalPrescribedDrinfeldNativeCyclicMarkingTransition
import RequestProject.Vasiu.NativeSectionTripleMultiple

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The actual nested kernel sections used by the named outgoing family,
not just flattened [3*N] sections, agree under the original transition. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic
variable (R : Type) [CommRing R]
  {i j : UnitDrinfeldLevel R} (hij : i ≤ j) (hthree : 3 ∣ i.val)
  (D : OriginalPrescribedDrinfeldAlgebra R i) (E : OriginalPrescribedDrinfeldAlgebra R j)
  (d N M : ℕ) (hd : 0 < d) (hi : i.val = d*(3*N)) (hj : j.val = d*(3*M))

include d hd hi hj

theorem originalStageCyclicCoefficient_nestedKernelFirst :
    nativeCurveIdentitySectionEquiv
      ((originalStageNativeCurve R D).map (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom)
      (originalStageNativeCurve R E) (originalStageNativeCurve_transition R hij hthree D E)
      (cyclicCoefficientSection (originalStageNativeCurve R D)
        (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom
        ((projectiveCommGroupScheme (originalStageNativeCurve R D)).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) 3
          ((projectiveCommGroupScheme (originalStageNativeCurve R D)).toAnthropicRelativeGroupLaw.nsmul
            (𝟙 _) N (originalStageNativeFirst R D)))) =
    (projectiveCommGroupScheme (originalStageNativeCurve R E)).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) 3
      ((projectiveCommGroupScheme (originalStageNativeCurve R E)).toAnthropicRelativeGroupLaw.nsmul
        (𝟙 _) M (originalStageNativeFirst R E)) := by
  simpa only [CommGroupSchemeOver.native_nsmul_three_nsmul] using!
    (originalStageCyclicCoefficient_kernelFirst R hij hthree D E d N M hd hi hj)

theorem originalStageCyclicCoefficient_nestedKernelSecond :
    nativeCurveIdentitySectionEquiv
      ((originalStageNativeCurve R D).map (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom)
      (originalStageNativeCurve R E) (originalStageNativeCurve_transition R hij hthree D E)
      (cyclicCoefficientSection (originalStageNativeCurve R D)
        (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom
        ((projectiveCommGroupScheme (originalStageNativeCurve R D)).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) 3
          ((projectiveCommGroupScheme (originalStageNativeCurve R D)).toAnthropicRelativeGroupLaw.nsmul
            (𝟙 _) N (originalStageNativeSecond R D)))) =
    (projectiveCommGroupScheme (originalStageNativeCurve R E)).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) 3
      ((projectiveCommGroupScheme (originalStageNativeCurve R E)).toAnthropicRelativeGroupLaw.nsmul
        (𝟙 _) M (originalStageNativeSecond R E)) := by
  simpa only [CommGroupSchemeOver.native_nsmul_three_nsmul] using!
    (originalStageCyclicCoefficient_kernelSecond R hij hthree D E d N M hd hi hj)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageCyclicCoefficient_nestedKernelFirst
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageCyclicCoefficient_nestedKernelSecond

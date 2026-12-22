import RequestProject.Vasiu.OriginalPrescribedDrinfeldNativeCoefficientSections
import RequestProject.Vasiu.OriginalPrescribedDrinfeldNativeTransitionMarkings
import RequestProject.Vasiu.NativeScalarPaddedMiddleDescent
import RequestProject.Vasiu.OriginalCyclicOutgoingGroundTransition

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic
variable (R : Type) [CommRing R]
variable {i j : UnitDrinfeldLevel R} (hij : i ≤ j) (hthree : 3 ∣ i.val)
variable (D : OriginalPrescribedDrinfeldAlgebra R i) (E : OriginalPrescribedDrinfeldAlgebra R j)
variable (b : ℕ) (hj : j.val=i.val*(b*b))

include hj

theorem originalStageScalarPadded_ratio : j.val/i.val=b*b := by
  rw [hj,Nat.mul_div_right _ (by have := i.two_le; omega)]

theorem originalStageScalarPadded_first :
    nativeCurveIdentitySectionEquiv
      ((originalStageNativeCurve R D).map (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom)
      (originalStageNativeCurve R E) (originalStageNativeCurve_transition R hij hthree D E)
      (cyclicCoefficientSection (originalStageNativeCurve R D)
        (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom
        (originalStageNativeFirst R D)) =
    nativeScalarPaddedReducedSection (originalStageNativeCurve R E) b (originalStageNativeFirst R E) := by
  change originalStageNativeCoefficientSection R hij hthree D E D.first = _
  rw [originalStageNativeCoefficientSection_eq]
  change originalStageTransitionSection R hij hthree D E D.first = _
  rw [originalStageTransition_first,originalStageScalarPadded_ratio R b hj]
  rfl

theorem originalStageScalarPadded_second :
    nativeCurveIdentitySectionEquiv
      ((originalStageNativeCurve R D).map (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom)
      (originalStageNativeCurve R E) (originalStageNativeCurve_transition R hij hthree D E)
      (cyclicCoefficientSection (originalStageNativeCurve R D)
        (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom
        (originalStageNativeSecond R D)) =
    nativeScalarPaddedReducedSection (originalStageNativeCurve R E) b (originalStageNativeSecond R E) := by
  change originalStageNativeCoefficientSection R hij hthree D E D.second = _
  rw [originalStageNativeCoefficientSection_eq]
  change originalStageTransitionSection R hij hthree D E D.second = _
  rw [originalStageTransition_second,originalStageScalarPadded_ratio R b hj]
  rfl

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageScalarPadded_first
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageScalarPadded_second

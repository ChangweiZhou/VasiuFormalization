import RequestProject.Vasiu.OriginalCyclicOutgoingSwapNativeInput
import RequestProject.Vasiu.NativeCyclicComplementaryComparisonMarked

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The actual complementary two-step family at the original finite source
stage. Its ground algebra is the original R-algebra, not a replacement old
CoordinateRing action. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic
variable (R : Type) [CommRing R] [IsNoetherianRing R]
variable {j : UnitDrinfeldLevel R} (D : OriginalPrescribedDrinfeldAlgebra R j)
local instance complementaryStageNoetherian : IsNoetherianRing D.carrier :=
  originalPrescribedDrinfeldAlgebra_isNoetherian R D
local instance complementaryStageGround : Algebra R D.carrier := outgoingSourceGroundAlgebra R D
variable (d N : ℕ) [NeZero d] [NeZero N] (hd : 2 ≤ d)
variable (hj : j.val=d*(3*(d*N)))

def originalComplementaryStageSecondFamily : OriginalMarkedFamily D.carrier :=
  cyclicComplementarySecondFamily R (originalStageNativeCurve R D) d N hd
    (originalStageNative_cyclicUpper_isUnit R D d (d*N) hj)
    (originalStageNativeFirst R D) (originalStageNativeSecond R D)
    (originalStageNative_cyclicUpper_basis R D d (d*N) hj)

def originalComplementaryStageFinalFamily : OriginalMarkedFamily D.carrier :=
  (originalComplementaryStageSecondFamily R D d N hd hj).swap

def originalComplementaryStageHigherFirst : SchemeHomOver (𝟙 (Spec (.of D.carrier)))
    (originalComplementaryStageFinalFamily R D d N hd hj).family.hom :=
  cyclicComplementaryHigherFirst R (originalStageNativeCurve R D) d N hd
    (originalStageNative_cyclicUpper_isUnit R D d (d*N) hj)
    (originalStageNativeFirst R D) (originalStageNativeSecond R D)
    (originalStageNative_cyclicUpper_basis R D d (d*N) hj)

def originalComplementaryStageHigherSecond : SchemeHomOver (𝟙 (Spec (.of D.carrier)))
    (originalComplementaryStageFinalFamily R D d N hd hj).family.hom :=
  cyclicComplementaryHigherSecond R (originalStageNativeCurve R D) d N hd
    (originalStageNative_cyclicUpper_isUnit R D d (d*N) hj)
    (originalStageNativeFirst R D) (originalStageNativeSecond R D)
    (originalStageNative_cyclicUpper_basis R D d (d*N) hj)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalComplementaryStageFinalFamily

import RequestProject.Vasiu.OriginalCyclicOutgoingNativeInput
import RequestProject.Vasiu.OriginalCyclicNestedStageSourceAlias
import RequestProject.Vasiu.OriginalClassifierNativeFamilyEqualityTransport

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! SAME original-stage nested and direct cyclic families. Both use the
original ground algebra and actual stage native curve and sections. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic OriginalMarkedFamily
variable (R : Type) [CommRing R] [IsNoetherianRing R]
variable {j : UnitDrinfeldLevel R} (D : OriginalPrescribedDrinfeldAlgebra R j)
local instance nestedSecondTransportNoetherian : IsNoetherianRing D.carrier :=
  originalPrescribedDrinfeldAlgebra_isNoetherian R D
local instance nestedSecondTransportGround : Algebra R D.carrier := outgoingSourceGroundAlgebra R D
variable (e d N : ℕ) [NeZero e] [NeZero d] [NeZero N] (he : 2 ≤ e) (hd : 2 ≤ d)
variable (hj : j.val=e*(3*(d*N)))
local notation "W" => originalStageNativeCurve R D
local notation "A" => originalStageNativeFirst R D
local notation "B" => originalStageNativeSecond R D
local notation "hu" => originalStageNative_cyclicUpper_isUnit R D e (d*N) hj
local notation "hb" => originalStageNative_cyclicUpper_basis R D e (d*N) hj

theorem originalNestedStage_second_heq :
    HEq (originalCyclicOutgoingSecond R D e (d*N) he hj)
      (nativeCyclicHigherMarkedSecond W e (d*N) he hu A B hb) := HEq.rfl

theorem originalNestedStage_nativeSecond_transport :
    nativeCurveIdentitySectionEquiv
      (classifierNativeCurve R (originalCyclicOutgoingFamily R D e (d*N) he hj))
      (cyclicNestedDegreeNativeCurve R W e d N he hu A B hb)
      (congrArg (classifierNativeCurve R) (originalNestedStage_markedSource_eq R D e d N he hj).symm)
      (classifierNativeSection R (originalCyclicOutgoingFamily R D e (d*N) he hj)
        (originalCyclicOutgoingSecond R D e (d*N) he hj)) =
      cyclicNestedDegreeNativeSecond R W e d N he hu A B hb :=
  classifierNativeSection_family_eq R
    (originalCyclicOutgoingFamily R D e (d*N) he hj)
    (cyclicNestedDegreeMarkedSource W e d N he hu A B hb)
    (originalNestedStage_markedSource_eq R D e d N he hj).symm _ _
    (originalNestedStage_second_heq R D e d N he hj)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalNestedStage_nativeSecond_transport

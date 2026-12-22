import RequestProject.Vasiu.OriginalCyclicNestedStageData
import RequestProject.Vasiu.OriginalCyclicNestedStageSourceAlias
import RequestProject.Vasiu.OriginalClassifierNativeHigherFamily
import RequestProject.Vasiu.ClassifierNativeHigherFamilyEquality
import RequestProject.Vasiu.OriginalMarkedFamilyEqualityGroupIso

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Explicit equality of the WHOLE actual nested second family with the exact
classifier-native boundary. No dependent native section-transport equality is
checked at the large finite-stage specialization. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic OriginalMarkedFamily
variable (R : Type) [CommRing R] [IsNoetherianRing R]
variable {j : UnitDrinfeldLevel R} (D : OriginalPrescribedDrinfeldAlgebra R j)
local instance nestedWholeFamilyNoetherian : IsNoetherianRing D.carrier :=
  originalPrescribedDrinfeldAlgebra_isNoetherian R D
local instance nestedWholeFamilyGround : Algebra R D.carrier := outgoingSourceGroundAlgebra R D
variable (e d N : ℕ) [NeZero e] [NeZero d] [NeZero N] (he : 2 ≤ e) (hd : 2 ≤ d)
variable (hj : j.val=e*(3*(d*N)))
local notation "W" => originalStageNativeCurve R D
local notation "A" => originalStageNativeFirst R D
local notation "B" => originalStageNativeSecond R D
local notation "hu" => originalStageNative_cyclicUpper_isUnit R D e (d*N) hj
local notation "hb" => originalStageNative_cyclicUpper_basis R D e (d*N) hj

variable (huTarget : IsUnit ((d*(3*N) : ℕ) : D.carrier))
variable (hbTarget : (originalCyclicOutgoingFamily R D e (d*N) he hj).family.toCommGroupSchemeOver.IsDrinfeldBasisOver
  (d*(3*N)) (𝟙 _) (originalCyclicOutgoingFirst R D e (d*N) he hj)
    (originalCyclicOutgoingSecond R D e (d*N) he hj))

theorem originalNestedStageSecondFamily_eq_classifierNativeHigher :
    originalNestedStageSecondFamily R D e d N he hd hj =
      classifierNativeHigherFamily R (originalCyclicOutgoingFamily R D e (d*N) he hj) d N hd huTarget
        (originalCyclicOutgoingFirst R D e (d*N) he hj)
        (originalCyclicOutgoingSecond R D e (d*N) he hj) hbTarget := by
  exact classifierNativeHigherFamily_eq R
    (cyclicNestedDegreeMarkedSource W e d N he hu A B hb)
    (originalCyclicOutgoingFamily R D e (d*N) he hj)
    (originalNestedStage_markedSource_eq R D e d N he hj)
    (nativeCyclicHigherMarkedFirst W e (d*N) he hu A B hb)
    (nativeCyclicHigherMarkedSecond W e (d*N) he hu A B hb)
    (originalCyclicOutgoingFirst R D e (d*N) he hj)
    (originalCyclicOutgoingSecond R D e (d*N) he hj)
    HEq.rfl HEq.rfl d N hd
    (cyclicNestedDegreeNative_level_unit e d N hu) huTarget
    (cyclicNestedDegreeNative_basis R W e d N he hu A B hb)
    (classifierNativeHigher_basis R (originalCyclicOutgoingFamily R D e (d*N) he hj)
      d N (originalCyclicOutgoingFirst R D e (d*N) he hj)
      (originalCyclicOutgoingSecond R D e (d*N) he hj) hbTarget)

def originalNestedStageSecondFamily_classifierGroupIso :
    Grp.mk (originalNestedStageSecondFamily R D e d N he hd hj).family.toCommGroupSchemeOver.overObj ≅
      Grp.mk (classifierNativeHigherFamily R (originalCyclicOutgoingFamily R D e (d*N) he hj) d N hd huTarget
        (originalCyclicOutgoingFirst R D e (d*N) he hj)
        (originalCyclicOutgoingSecond R D e (d*N) he hj) hbTarget).family.toCommGroupSchemeOver.overObj :=
  equalityGroupIso _ _
    (originalNestedStageSecondFamily_eq_classifierNativeHigher R D e d N he hd hj huTarget hbTarget)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalNestedStageSecondFamily_eq_classifierNativeHigher
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalNestedStageSecondFamily_classifierGroupIso

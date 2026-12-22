import RequestProject.Vasiu.OriginalCyclicNestedClassifierBoundaryFamily
import RequestProject.Vasiu.OriginalCyclicNestedStageWholeHigherSections

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Transport from the SAME constructed nested quotient to the exact
classifier-native receiver is by a proved whole-family equality, with
literal group/carrier/marking readbacks. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic OriginalMarkedFamily
variable (R : Type) [CommRing R] [IsNoetherianRing R]
variable {j k : UnitDrinfeldLevel R}
variable (D : OriginalPrescribedDrinfeldAlgebra R j) (E : OriginalPrescribedDrinfeldAlgebra R k)
local instance nestedBoundaryTransportNoetherianD : IsNoetherianRing D.carrier := originalPrescribedDrinfeldAlgebra_isNoetherian R D
local instance nestedBoundaryTransportNoetherianE : IsNoetherianRing E.carrier := originalPrescribedDrinfeldAlgebra_isNoetherian R E
local instance nestedBoundaryTransportGroundD : Algebra R D.carrier := outgoingSourceGroundAlgebra R D
local instance nestedBoundaryTransportGroundE : Algebra R E.carrier := outgoingSourceGroundAlgebra R E
variable (e d N : ℕ) [NeZero e] [NeZero d] [NeZero N] (he : 2 ≤ e) (hd : 2 ≤ d)
variable (hj : j.val=e*(3*(d*N))) (hk : k.val=3*(d*N))

local notation "M" => originalCyclicOutgoingFamily R D e (d*N) he hj
local notation "U" => originalCyclicOutgoingFirst R D e (d*N) he hj
local notation "V" => originalCyclicOutgoingSecond R D e (d*N) he hj
local notation "α" => AlgHom.toRingHom (originalCyclicOutgoingAlgebra R D e (d*N) he hj E hk)
local notation "hkU" => originalNestedBoundaryMiddleIndex d N hk
local notation "huTarget" => cyclicCoefficient_level_unit α (d*(3*N)) (originalStageNative_cyclicUpper_isUnit R E d N hkU)
local notation "hbTarget" => originalNestedStageOutgoing_basis R D e d N he hj
local notation "L" => originalNestedStageSecondFamily R D e d N he hd hj
local notation "K" => originalNestedStageClassifierBoundaryFamily R D E e d N he hd hj hk

theorem originalNestedStageClassifierBoundary_eq : L = K :=
  originalNestedStageSecondFamily_eq_classifierNativeHigher R D e d N he hd hj huTarget hbTarget

def originalNestedStageClassifierBoundaryGroupTransport :
    Grp.mk (L).family.toCommGroupSchemeOver.overObj ≅ Grp.mk (K).family.toCommGroupSchemeOver.overObj :=
  equalityGroupIso L K (originalNestedStageClassifierBoundary_eq R D E e d N he hd hj hk)

def originalNestedStageClassifierBoundaryCarrierTransport : (L).family.carrier ≅ (K).family.carrier :=
  equalityCarrierIso L K (originalNestedStageClassifierBoundary_eq R D E e d N he hd hj hk)

theorem originalNestedStageClassifierBoundaryGroupTransport_hom_left :
    (originalNestedStageClassifierBoundaryGroupTransport R D E e d N he hd hj hk).hom.hom.hom.left =
      (originalNestedStageClassifierBoundaryCarrierTransport R D E e d N he hd hj hk).hom :=
  equalityGroupIso_hom_left L K (originalNestedStageClassifierBoundary_eq R D E e d N he hd hj hk)

theorem originalNestedStageClassifierBoundaryCarrierTransport_marked :
    AbelianSchemeCore.OriginalMarkedCarrierComparison (L).family (K).family
      (L).first (L).second (K).first (K).second
      (originalNestedStageClassifierBoundaryCarrierTransport R D E e d N he hd hj hk) :=
  equalityCarrierIso_marked L K (originalNestedStageClassifierBoundary_eq R D E e d N he hd hj hk)

def originalNestedStageClassifierBoundaryHigherFirst :
    SchemeHomOver (𝟙 (Spec (.of D.carrier))) (K).family.hom :=
  nativeCyclicHigherMarkedFirst (classifierNativeCurve R M) d N hd huTarget
    (classifierNativeSection R M U) (classifierNativeSection R M V)
    (classifierNativeHigher_basis R M d N U V hbTarget)

theorem originalNestedStageClassifierBoundaryCarrierTransport_higherFirst :
    (originalNestedStageHigherFirst R D e d N he hd hj).val ≫
      (originalNestedStageClassifierBoundaryCarrierTransport R D E e d N he hd hj hk).hom =
      (originalNestedStageClassifierBoundaryHigherFirst R D E e d N he hd hj hk).val :=
  equalityCarrierIso_section L K (originalNestedStageClassifierBoundary_eq R D E e d N he hd hj hk)
    (originalNestedStageHigherFirst R D e d N he hd hj)
    (originalNestedStageClassifierBoundaryHigherFirst R D E e d N he hd hj hk)
    (originalNestedStage_classifierHigherFirst_heq R D e d N he hd hj huTarget hbTarget)

def originalNestedStageClassifierBoundaryHigherSecond :
    SchemeHomOver (𝟙 (Spec (.of D.carrier))) (K).family.hom :=
  nativeCyclicHigherMarkedSecond (classifierNativeCurve R M) d N hd huTarget
    (classifierNativeSection R M U) (classifierNativeSection R M V)
    (classifierNativeHigher_basis R M d N U V hbTarget)

theorem originalNestedStageClassifierBoundaryCarrierTransport_higherSecond :
    (originalNestedStageHigherSecond R D e d N he hd hj).val ≫
      (originalNestedStageClassifierBoundaryCarrierTransport R D E e d N he hd hj hk).hom =
      (originalNestedStageClassifierBoundaryHigherSecond R D E e d N he hd hj hk).val :=
  equalityCarrierIso_section L K (originalNestedStageClassifierBoundary_eq R D E e d N he hd hj hk)
    (originalNestedStageHigherSecond R D e d N he hd hj)
    (originalNestedStageClassifierBoundaryHigherSecond R D E e d N he hd hj hk)
    (originalNestedStage_classifierHigherSecond_heq R D e d N he hd hj huTarget hbTarget)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalNestedStageClassifierBoundary_eq
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalNestedStageClassifierBoundaryCarrierTransport_marked
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalNestedStageClassifierBoundaryCarrierTransport_higherFirst
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalNestedStageClassifierBoundaryCarrierTransport_higherSecond

import RequestProject.Vasiu.OriginalCyclicNestedStageCoefficientIso
import RequestProject.Vasiu.OriginalCyclicNestedClassifierBoundaryMarked
import RequestProject.Vasiu.UniversalMarkedPullbackEqualityIso

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The actual second outgoing quotient pulled along Out (without a swap) is
compared to the constructed nested second quotient. Source equation
and both generator alignments come from the original finite-stage maps. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic
variable (R : Type) [CommRing R] [IsNoetherianRing R]
variable {j k : UnitDrinfeldLevel R}
variable (D : OriginalPrescribedDrinfeldAlgebra R j) (E : OriginalPrescribedDrinfeldAlgebra R k)
local instance nestedMarkedNoetherianD : IsNoetherianRing D.carrier :=
  originalPrescribedDrinfeldAlgebra_isNoetherian R D
local instance nestedMarkedNoetherianE : IsNoetherianRing E.carrier :=
  originalPrescribedDrinfeldAlgebra_isNoetherian R E
local instance nestedMarkedGroundD : Algebra R D.carrier := outgoingSourceGroundAlgebra R D
local instance nestedMarkedGroundE : Algebra R E.carrier := outgoingSourceGroundAlgebra R E
variable (e d N : ℕ) [NeZero e] [NeZero d] [NeZero N] (he : 2 ≤ e) (hd : 2 ≤ d)
variable (hj : j.val=e*(3*(d*N))) (hk : k.val=3*(d*N))

local notation "α" => AlgHom.toRingHom (originalCyclicOutgoingAlgebra R D e (d*N) he hj E hk)
local notation "WD" => originalStageNativeCurve R D
local notation "WE" => originalStageNativeCurve R E
local notation "AD" => originalStageNativeFirst R D
local notation "BD" => originalStageNativeSecond R D
local notation "AE" => originalStageNativeFirst R E
local notation "BE" => originalStageNativeSecond R E
local notation "huD" => originalStageNative_cyclicUpper_isUnit R D e (d*N) hj
local notation "hbD" => originalStageNative_cyclicUpper_basis R D e (d*N) hj
local notation "hkU" => originalNestedMiddleIndex d N hk
local notation "V" => cyclicNestedDegreeNativeCurve R WD e d N he huD AD BD hbD
local notation "P" => cyclicNestedDegreeNativeFirst R WD e d N he huD AD BD hbD
local notation "Q" => cyclicNestedDegreeNativeSecond R WD e d N he huD AD BD hbD

local notation "F0" => originalCyclicOutgoingFamily R E d N hd hkU
local notation "FS" => originalNestedStageSecondFamily R D e d N he hd hj

local notation "FB" => originalNestedStageClassifierBoundaryFamily R D E e d N he hd hj hk

def originalNestedStageCoefficientCarrierIso :
    (FS).family.carrier ≅ ((F0).baseChange α).family.carrier :=
  originalNestedStageClassifierBoundaryCarrierTransport R D E e d N he hd hj hk ≪≫
    originalNestedStageClassifierBoundaryCarrierIso R D E e d N he hd hj hk

theorem originalNestedStageCoefficientCarrierIso_spec :
    AbelianSchemeCore.OriginalMarkedCarrierComparison (FS).family ((F0).baseChange α).family
      (FS).first (FS).second ((F0).baseChange α).first ((F0).baseChange α).second
      (originalNestedStageCoefficientCarrierIso R D E e d N he hd hj hk) :=
  AbelianSchemeCore.originalMarkedCarrierComparison_trans
    (FS).family (FB).family ((F0).baseChange α).family
    (FS).first (FS).second (FB).first (FB).second
    ((F0).baseChange α).first ((F0).baseChange α).second
    (originalNestedStageClassifierBoundaryCarrierTransport R D E e d N he hd hj hk)
    (originalNestedStageClassifierBoundaryCarrierIso R D E e d N he hd hj hk)
    (originalNestedStageClassifierBoundaryCarrierTransport_marked R D E e d N he hd hj hk)
    (originalNestedStageClassifierBoundaryCarrierIso_spec R D E e d N he hd hj hk)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalNestedStageCoefficientCarrierIso_spec

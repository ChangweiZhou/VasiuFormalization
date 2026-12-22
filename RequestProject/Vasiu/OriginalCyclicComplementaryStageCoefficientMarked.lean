import RequestProject.Vasiu.OriginalCyclicComplementaryStageCoefficientIso
import RequestProject.Vasiu.NativeCyclicHigherCoefficientMarkedComparison

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The actual second outgoing quotient pulled along Out followed by S is
compared to the constructed complementary second quotient. Source equation
and both generator alignments come from the original finite-stage maps. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic
variable (R : Type) [CommRing R] [IsNoetherianRing R]
variable {j k : UnitDrinfeldLevel R}
variable (D : OriginalPrescribedDrinfeldAlgebra R j) (E : OriginalPrescribedDrinfeldAlgebra R k)
local instance complementaryMarkedNoetherianD : IsNoetherianRing D.carrier :=
  originalPrescribedDrinfeldAlgebra_isNoetherian R D
local instance complementaryMarkedNoetherianE : IsNoetherianRing E.carrier :=
  originalPrescribedDrinfeldAlgebra_isNoetherian R E
local instance complementaryMarkedGroundD : Algebra R D.carrier := outgoingSourceGroundAlgebra R D
local instance complementaryMarkedGroundE : Algebra R E.carrier := outgoingSourceGroundAlgebra R E
variable (d N : ℕ) [NeZero d] [NeZero N] (hd : 2 ≤ d)
variable (hj : j.val=d*(3*(d*N))) (hk : k.val=3*(d*N))

local notation "α" => AlgHom.toRingHom (originalCyclicOutgoingSwapAlgebra R D d (d*N) hd hj E hk)
local notation "WD" => originalStageNativeCurve R D
local notation "WE" => originalStageNativeCurve R E
local notation "AD" => originalStageNativeFirst R D
local notation "BD" => originalStageNativeSecond R D
local notation "AE" => originalStageNativeFirst R E
local notation "BE" => originalStageNativeSecond R E
local notation "huD" => originalStageNative_cyclicUpper_isUnit R D d (d*N) hj
local notation "hbD" => originalStageNative_cyclicUpper_basis R D d (d*N) hj
local notation "hkU" => originalComplementaryMiddleIndex d N hk
local notation "V" => cyclicComplementaryNativeCurve R WD d N hd huD AD BD hbD
local notation "P" => cyclicComplementaryNativeFirst R WD d N hd huD AD BD hbD
local notation "Q" => cyclicComplementaryNativeSecond R WD d N hd huD AD BD hbD

local notation "F0" => originalCyclicOutgoingFamily R E d N hd hkU
local notation "FS" => originalComplementaryStageSecondFamily R D d N hd hj

def originalComplementaryStageCoefficientCarrierIso :
    (FS).family.carrier ≅ ((F0).baseChange α).family.carrier :=
  nativeCyclicHigherCoefficientCarrierIso WE α V
    (originalCyclicOutgoingSwap_nativeCurve R D d (d*N) hd hj E hk) d N hd
    (originalStageNative_cyclicUpper_isUnit R E d N hkU) AE BE P Q
    (originalCyclicOutgoingSwapNativeSection_first R D d (d*N) hd hj E hk)
    (originalCyclicOutgoingSwapNativeSection_second R D d (d*N) hd hj E hk)
    (originalStageNative_cyclicUpper_basis R E d N hkU)
    (cyclicComplementaryNative_basis R WD d N hd huD AD BD hbD)

theorem originalComplementaryStageCoefficientCarrierIso_spec :
    AbelianSchemeCore.OriginalMarkedCarrierComparison (FS).family ((F0).baseChange α).family
      (FS).first (FS).second ((F0).baseChange α).first ((F0).baseChange α).second
      (originalComplementaryStageCoefficientCarrierIso R D E d N hd hj hk) :=
  nativeCyclicHigherCoefficientCarrierIso_spec WE α V
    (originalCyclicOutgoingSwap_nativeCurve R D d (d*N) hd hj E hk) d N hd
    (originalStageNative_cyclicUpper_isUnit R E d N hkU) AE BE P Q
    (originalCyclicOutgoingSwapNativeSection_first R D d (d*N) hd hj E hk)
    (originalCyclicOutgoingSwapNativeSection_second R D d (d*N) hd hj E hk)
    (originalStageNative_cyclicUpper_basis R E d N hkU)
    (cyclicComplementaryNative_basis R WD d N hd huD AD BD hbD)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalComplementaryStageCoefficientCarrierIso_spec

import RequestProject.Vasiu.OriginalCyclicComplementaryStageCoefficientMarked
import RequestProject.Vasiu.NativeCyclicHigherCoefficientHigherComparison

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
local instance complementaryHigherNoetherianD : IsNoetherianRing D.carrier :=
  originalPrescribedDrinfeldAlgebra_isNoetherian R D
local instance complementaryHigherNoetherianE : IsNoetherianRing E.carrier :=
  originalPrescribedDrinfeldAlgebra_isNoetherian R E
local instance complementaryHigherGroundD : Algebra R D.carrier := outgoingSourceGroundAlgebra R D
local instance complementaryHigherGroundE : Algebra R E.carrier := outgoingSourceGroundAlgebra R E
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

local notation "H0" => AbelianSchemeCore.toCommGroupSchemeOver (OriginalMarkedFamily.family (F0))
local notation "HS" => AbelianSchemeCore.toCommGroupSchemeOver (OriginalMarkedFamily.family (FS))
local notation "b" => Spec.map (CommRingCat.ofHom α)
local notation "ec" => originalComplementaryStageCoefficientGroupIso R D E d N hd hj hk

/-- Before the final swap, the first outgoing generator is the final second. -/
theorem originalComplementaryStageCoefficient_higherFirst :
    (HS).groupObjectIsoSection ((H0).baseChange b) ec (𝟙 _)
      (originalComplementaryStageHigherSecond R D d N hd hj) =
    (H0).baseChangeLiftSection b (GoodReductionJacobian.schemeHomOverComp b (Category.comp_id b)
      (originalCyclicOutgoingFirst R E d N hd hkU)) :=
  nativeCyclicHigherCoefficient_higherFirst WE α V
    (originalCyclicOutgoingSwap_nativeCurve R D d (d*N) hd hj E hk) d N hd
    (originalStageNative_cyclicUpper_isUnit R E d N hkU) AE BE P Q
    (originalCyclicOutgoingSwapNativeSection_first R D d (d*N) hd hj E hk)
    (originalCyclicOutgoingSwapNativeSection_second R D d (d*N) hd hj E hk)
    (originalStageNative_cyclicUpper_basis R E d N hkU)
    (cyclicComplementaryNative_basis R WD d N hd huD AD BD hbD)

/-- Before the final swap, the second outgoing generator is the final first. -/
theorem originalComplementaryStageCoefficient_higherSecond :
    (HS).groupObjectIsoSection ((H0).baseChange b) ec (𝟙 _)
      (originalComplementaryStageHigherFirst R D d N hd hj) =
    (H0).baseChangeLiftSection b (GoodReductionJacobian.schemeHomOverComp b (Category.comp_id b)
      (originalCyclicOutgoingSecond R E d N hd hkU)) :=
  nativeCyclicHigherCoefficient_higherSecond WE α V
    (originalCyclicOutgoingSwap_nativeCurve R D d (d*N) hd hj E hk) d N hd
    (originalStageNative_cyclicUpper_isUnit R E d N hkU) AE BE P Q
    (originalCyclicOutgoingSwapNativeSection_first R D d (d*N) hd hj E hk)
    (originalCyclicOutgoingSwapNativeSection_second R D d (d*N) hd hj E hk)
    (originalStageNative_cyclicUpper_basis R E d N hkU)
    (cyclicComplementaryNative_basis R WD d N hd huD AD BD hbD)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalComplementaryStageCoefficient_higherFirst
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalComplementaryStageCoefficient_higherSecond

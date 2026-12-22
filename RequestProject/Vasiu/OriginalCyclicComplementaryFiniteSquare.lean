import RequestProject.Vasiu.OriginalCyclicComplementaryFinalPoint
import RequestProject.Vasiu.OriginalComplementaryStageReturnClassifier
import RequestProject.Vasiu.CyclicDoubleDegreeIndexArithmetic
import RequestProject.Vasiu.OriginalPrescribedDrinfeldTransition
import RequestProject.Vasiu.OriginalPrescribedDrinfeldPointsExt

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
local instance complementarySquareNoetherianD : IsNoetherianRing D.carrier :=
  originalPrescribedDrinfeldAlgebra_isNoetherian R D
local instance complementarySquareNoetherianE : IsNoetherianRing E.carrier :=
  originalPrescribedDrinfeldAlgebra_isNoetherian R E
local instance complementarySquareGroundD : Algebra R D.carrier := outgoingSourceGroundAlgebra R D
local instance complementarySquareGroundE : Algebra R E.carrier := outgoingSourceGroundAlgebra R E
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

open OriginalMarkedFamily
local notation "e" => originalComplementaryStageCoefficientCarrierIso R D E d N hd hj hk
local notation "he" => originalComplementaryStageCoefficientCarrierIso_spec R D E d N hd hj hk
local notation "φ" => originalCyclicOutgoingSwapAlgebra R D d (d*N) hd hj E hk

variable {i : UnitDrinfeldLevel R} (F : OriginalPrescribedDrinfeldAlgebra R i)
variable (hi : i.val=3*N)
local instance complementarySquareGroundF : Algebra R F.carrier := outgoingSourceGroundAlgebra R F

local notation "β" => originalComplementarySecondPointAlgebra R D E d N hd hj hk F hi
local notation "L" => originalComplementaryStageFinalFamily R D d N hd hj

theorem originalCyclicComplementary_finiteSquare (hij : i ≤ j) (hthree : 3 ∣ i.val) :
    originalCyclicOutgoingMap R D d (d*N) hd hj E hk ≫ originalStageSwapMap R E ≫
      originalCyclicOutgoingMap R E d N hd hkU F hi ≫ originalStageSwapMap R F =
    originalPrescribedDrinfeldTransitionMap R hij hthree F D := by
  rw [← originalComplementaryFinalPoint_fourMaps R D E d N hd hj hk F hi]
  have hs := originalComplementaryFinalPoint_spec R D E d N hd hj hk F hi
  have hn := cyclicDoubleDegree_index_quotient d N i.val j.val hi hj
  apply F.points_ext
    (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (β))) ≫ originalStageSwapMap R F)
    (originalPrescribedDrinfeldTransitionMap R hij hthree F D)
  · exact (hs.1.trans (originalComplementaryStage_classifier R D d N hd hj)).trans D.baseMap_eq_spec
  · exact (originalPrescribedDrinfeldTransitionMap_over R hij hthree F D).trans D.baseMap_eq_spec
  · rw [originalPrescribedDrinfeldTransitionMap_first,hn]
    exact hs.2.1.trans (originalComplementaryStage_projected_first R D d N hd hj)
  · rw [originalPrescribedDrinfeldTransitionMap_second,hn]
    exact hs.2.2.trans (originalComplementaryStage_projected_second R D d N hd hj)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicComplementary_finiteSquare

import RequestProject.Vasiu.OriginalCyclicNestedStageNativeCurve
import RequestProject.Vasiu.OriginalCyclicNestedClassifierBoundaryGroupIso
import RequestProject.Vasiu.OriginalCyclicNestedClassifierBoundaryTransport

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
local instance nestedCoefficientNoetherianD : IsNoetherianRing D.carrier :=
  originalPrescribedDrinfeldAlgebra_isNoetherian R D
local instance nestedCoefficientNoetherianE : IsNoetherianRing E.carrier :=
  originalPrescribedDrinfeldAlgebra_isNoetherian R E
local instance nestedCoefficientGroundD : Algebra R D.carrier := outgoingSourceGroundAlgebra R D
local instance nestedCoefficientGroundE : Algebra R E.carrier := outgoingSourceGroundAlgebra R E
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

def originalNestedStageCoefficientGroupIso :
    Grp.mk (originalNestedStageSecondFamily R D e d N he hd hj).family.toCommGroupSchemeOver.overObj ≅
    Grp.mk ((originalCyclicOutgoingFamily R E d N hd hkU).family.toCommGroupSchemeOver.baseChange
      (Spec.map (CommRingCat.ofHom α))).overObj :=
  originalNestedStageClassifierBoundaryGroupTransport R D E e d N he hd hj hk ≪≫
    originalNestedStageClassifierBoundaryGroupIso R D E e d N he hd hj hk

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalNestedStageCoefficientGroupIso

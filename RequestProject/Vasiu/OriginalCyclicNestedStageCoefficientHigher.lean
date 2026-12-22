import RequestProject.Vasiu.OriginalCyclicNestedStageCoefficientMarked
import RequestProject.Vasiu.OriginalCyclicNestedClassifierBoundaryHigher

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
local instance nestedHigherNoetherianD : IsNoetherianRing D.carrier :=
  originalPrescribedDrinfeldAlgebra_isNoetherian R D
local instance nestedHigherNoetherianE : IsNoetherianRing E.carrier :=
  originalPrescribedDrinfeldAlgebra_isNoetherian R E
local instance nestedHigherGroundD : Algebra R D.carrier := outgoingSourceGroundAlgebra R D
local instance nestedHigherGroundE : Algebra R E.carrier := outgoingSourceGroundAlgebra R E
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

local notation "H0" => AbelianSchemeCore.toCommGroupSchemeOver (OriginalMarkedFamily.family (F0))
local notation "HS" => AbelianSchemeCore.toCommGroupSchemeOver (OriginalMarkedFamily.family (FS))
local notation "b" => Spec.map (CommRingCat.ofHom α)
local notation "ec" => originalNestedStageCoefficientGroupIso R D E e d N he hd hj hk

theorem originalNestedStageCoefficient_higherFirst :
    (originalNestedStageHigherFirst R D e d N he hd hj).val ≫
      (originalNestedStageCoefficientCarrierIso R D E e d N he hd hj hk).hom =
    ((F0).family.localMarkedLiftSection b (originalCyclicOutgoingFirst R E d N hd hkU)).val := by
  rw [originalNestedStageCoefficientCarrierIso,Iso.trans_hom,← Category.assoc,
    originalNestedStageClassifierBoundaryCarrierTransport_higherFirst,
    originalNestedStageClassifierBoundary_higherFirst]

theorem originalNestedStageCoefficient_higherSecond :
    (originalNestedStageHigherSecond R D e d N he hd hj).val ≫
      (originalNestedStageCoefficientCarrierIso R D E e d N he hd hj hk).hom =
    ((F0).family.localMarkedLiftSection b (originalCyclicOutgoingSecond R E d N hd hkU)).val := by
  rw [originalNestedStageCoefficientCarrierIso,Iso.trans_hom,← Category.assoc,
    originalNestedStageClassifierBoundaryCarrierTransport_higherSecond,
    originalNestedStageClassifierBoundary_higherSecond]

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalNestedStageCoefficient_higherFirst
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalNestedStageCoefficient_higherSecond

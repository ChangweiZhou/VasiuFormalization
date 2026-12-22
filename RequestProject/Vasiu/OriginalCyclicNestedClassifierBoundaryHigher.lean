import RequestProject.Vasiu.OriginalCyclicNestedClassifierBoundaryFamily
import RequestProject.Vasiu.OriginalCyclicNestedClassifierBoundaryTransport
import RequestProject.Vasiu.OriginalCyclicNestedClassifierBoundaryMarked
import RequestProject.Vasiu.OriginalClassifierPointHigherHigherComparison

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Exact outgoing-classifier model of the second stage, before transporting
it to the SAME already constructed nested quotient family. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic OriginalMarkedFamily
variable (R : Type) [CommRing R] [IsNoetherianRing R]
variable {j k : UnitDrinfeldLevel R}
variable (D : OriginalPrescribedDrinfeldAlgebra R j) (E : OriginalPrescribedDrinfeldAlgebra R k)
local instance nestedBoundaryHigherNoetherianD : IsNoetherianRing D.carrier := originalPrescribedDrinfeldAlgebra_isNoetherian R D
local instance nestedBoundaryHigherNoetherianE : IsNoetherianRing E.carrier := originalPrescribedDrinfeldAlgebra_isNoetherian R E
local instance nestedBoundaryHigherGroundD : Algebra R D.carrier := outgoingSourceGroundAlgebra R D
local instance nestedBoundaryHigherGroundE : Algebra R E.carrier := outgoingSourceGroundAlgebra R E
variable (e d N : ℕ) [NeZero e] [NeZero d] [NeZero N] (he : 2 ≤ e) (hd : 2 ≤ d)
variable (hj : j.val=e*(3*(d*N))) (hk : k.val=3*(d*N))

local notation "M" => originalCyclicOutgoingFamily R D e (d*N) he hj
local notation "U" => originalCyclicOutgoingFirst R D e (d*N) he hj
local notation "V" => originalCyclicOutgoingSecond R D e (d*N) he hj
local notation "α" => AlgHom.toRingHom (originalCyclicOutgoingAlgebra R D e (d*N) he hj E hk)
local notation "hkU" => originalNestedBoundaryMiddleIndex d N hk

local notation "F0" => originalCyclicOutgoingFamily R E d N hd hkU

theorem originalNestedStageClassifierBoundary_higherFirst :
    (originalNestedStageClassifierBoundaryHigherFirst R D E e d N he hd hj hk).val ≫
      (originalNestedStageClassifierBoundaryCarrierIso R D E e d N he hd hj hk).hom =
    ((F0).family.localMarkedLiftSection (Spec.map (CommRingCat.ofHom α))
      (originalCyclicOutgoingFirst R E d N hd hkU)).val :=
  classifierPointHigherCoefficient_higherFirst R E (M) α
    (originalCyclicOutgoing_nativeCoefficient R D e (d*N) he hj E hk) d N hd
    (originalStageNative_cyclicUpper_isUnit R E d N hkU) E.first E.second U V
    (by rw [originalCyclicOutgoingAlgebra_spec]; exact (originalCyclicOutgoingMap_spec R D e (d*N) he hj E hk).2.1)
    (by rw [originalCyclicOutgoingAlgebra_spec]; exact (originalCyclicOutgoingMap_spec R D e (d*N) he hj E hk).2.2)
    (originalStageNative_cyclicUpper_basis R E d N hkU)
    (originalNestedStageOutgoing_basis R D e d N he hj)

theorem originalNestedStageClassifierBoundary_higherSecond :
    (originalNestedStageClassifierBoundaryHigherSecond R D E e d N he hd hj hk).val ≫
      (originalNestedStageClassifierBoundaryCarrierIso R D E e d N he hd hj hk).hom =
    ((F0).family.localMarkedLiftSection (Spec.map (CommRingCat.ofHom α))
      (originalCyclicOutgoingSecond R E d N hd hkU)).val :=
  classifierPointHigherCoefficient_higherSecond R E (M) α
    (originalCyclicOutgoing_nativeCoefficient R D e (d*N) he hj E hk) d N hd
    (originalStageNative_cyclicUpper_isUnit R E d N hkU) E.first E.second U V
    (by rw [originalCyclicOutgoingAlgebra_spec]; exact (originalCyclicOutgoingMap_spec R D e (d*N) he hj E hk).2.1)
    (by rw [originalCyclicOutgoingAlgebra_spec]; exact (originalCyclicOutgoingMap_spec R D e (d*N) he hj E hk).2.2)
    (originalStageNative_cyclicUpper_basis R E d N hkU)
    (originalNestedStageOutgoing_basis R D e d N he hj)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalNestedStageClassifierBoundary_higherFirst
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalNestedStageClassifierBoundary_higherSecond

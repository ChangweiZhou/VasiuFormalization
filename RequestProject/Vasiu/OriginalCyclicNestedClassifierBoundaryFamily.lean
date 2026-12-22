import RequestProject.Vasiu.OriginalCyclicOutgoingNativeInput
import RequestProject.Vasiu.OriginalClassifierNativeHigherFamily
import RequestProject.Vasiu.NativeCubicCyclicQuotientCoefficientComparison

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
local instance nestedBoundaryNoetherianD : IsNoetherianRing D.carrier := originalPrescribedDrinfeldAlgebra_isNoetherian R D
local instance nestedBoundaryNoetherianE : IsNoetherianRing E.carrier := originalPrescribedDrinfeldAlgebra_isNoetherian R E
local instance nestedBoundaryGroundD : Algebra R D.carrier := outgoingSourceGroundAlgebra R D
local instance nestedBoundaryGroundE : Algebra R E.carrier := outgoingSourceGroundAlgebra R E
variable (e d N : ℕ) [NeZero e] [NeZero d] [NeZero N] (he : 2 ≤ e) (hd : 2 ≤ d)
variable (hj : j.val=e*(3*(d*N))) (hk : k.val=3*(d*N))

theorem originalNestedBoundaryMiddleIndex {m : ℕ} (d N : ℕ)
    (h : m=3*(d*N)) : m=d*(3*N) := h.trans (by ac_rfl)

local notation "M" => originalCyclicOutgoingFamily R D e (d*N) he hj
local notation "U" => originalCyclicOutgoingFirst R D e (d*N) he hj
local notation "V" => originalCyclicOutgoingSecond R D e (d*N) he hj
local notation "α" => AlgHom.toRingHom (originalCyclicOutgoingAlgebra R D e (d*N) he hj E hk)
local notation "hkU" => originalNestedBoundaryMiddleIndex d N hk

theorem originalNestedStageOutgoing_basis :
    (M).family.toCommGroupSchemeOver.IsDrinfeldBasisOver (d*(3*N)) (𝟙 _) U V := by
  have hlevel : 3*(d*N)=d*(3*N) := by ac_rfl
  rw [← hlevel]
  exact nativeCyclicHigherMarked_basis (originalStageNativeCurve R D) e (d*N) he
    (originalStageNative_cyclicUpper_isUnit R D e (d*N) hj)
    (originalStageNativeFirst R D) (originalStageNativeSecond R D)
    (originalStageNative_cyclicUpper_basis R D e (d*N) hj)

def originalNestedStageClassifierBoundaryFamily : OriginalMarkedFamily D.carrier :=
  classifierNativeHigherFamily R (M) d N hd
    (cyclicCoefficient_level_unit α (d*(3*N)) (originalStageNative_cyclicUpper_isUnit R E d N hkU))
    U V (originalNestedStageOutgoing_basis R D e d N he hj)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalNestedStageOutgoing_basis
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalNestedStageClassifierBoundaryFamily

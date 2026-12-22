import RequestProject.Vasiu.OriginalCyclicNestedStageData
import RequestProject.Vasiu.NativeCubicCyclicCoefficientBasis
import RequestProject.Vasiu.NativeCubicCurveIdentityBasisTransport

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
local instance nestedNativeTokenNoetherianD : IsNoetherianRing D.carrier :=
  originalPrescribedDrinfeldAlgebra_isNoetherian R D
local instance nestedNativeTokenNoetherianE : IsNoetherianRing E.carrier :=
  originalPrescribedDrinfeldAlgebra_isNoetherian R E
local instance nestedNativeTokenGroundD : Algebra R D.carrier := outgoingSourceGroundAlgebra R D
local instance nestedNativeTokenGroundE : Algebra R E.carrier := outgoingSourceGroundAlgebra R E
variable (e d N : ℕ) [NeZero e] [NeZero d] [NeZero N] (he : 2 ≤ e) (hd : 2 ≤ d)
variable (hj : j.val=e*(3*(d*N))) (hk : k.val=3*(d*N))

theorem originalNestedMiddleIndex {m : ℕ} (d N : ℕ)
    (hindex : m=3*(d*N)) : m=d*(3*N) := hindex.trans (by ac_rfl)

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

theorem originalNestedStage_nativeCurve : WeierstrassCurve.map (WE) α = V :=
  originalCyclicOutgoing_nativeCurve R D e (d*N) he hj E hk

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalNestedStage_nativeCurve

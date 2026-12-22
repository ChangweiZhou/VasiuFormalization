import RequestProject.Vasiu.OriginalCyclicNestedStageData
import RequestProject.Vasiu.NativeCyclicNestedDegreeComparisonClassifier

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The actual direct family is the original degree-e*d outgoing family on
the SAME stage. Chosen classifiers and projected ordered labels agree by the
produced nested/direct marked comparison. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic OriginalMarkedFamily
variable (R : Type) [CommRing R] [IsNoetherianRing R]
variable {j : UnitDrinfeldLevel R} (D : OriginalPrescribedDrinfeldAlgebra R j)
local instance nestedDirectReadbackNoetherian : IsNoetherianRing D.carrier :=
  originalPrescribedDrinfeldAlgebra_isNoetherian R D
local instance nestedDirectReadbackGround : Algebra R D.carrier := outgoingSourceGroundAlgebra R D
variable (e d N : ℕ) [NeZero e] [NeZero d] [NeZero N] (he : 2 ≤ e) (hd : 2 ≤ d)
variable (hj : j.val=e*(3*(d*N)))

theorem originalNestedProductIndex {m : ℕ} (e d N : ℕ)
    (h : m=e*(3*(d*N))) : m=(e*d)*(3*N) := h.trans (by ac_rfl)

local notation "W" => originalStageNativeCurve R D
local notation "A" => originalStageNativeFirst R D
local notation "B" => originalStageNativeSecond R D
local notation "hu" => originalStageNative_cyclicUpper_isUnit R D e (d*N) hj
local notation "hb" => originalStageNative_cyclicUpper_basis R D e (d*N) hj
local notation "hp" => cyclicNestedDegree_product_bound e d he hd
local notation "hjP" => originalNestedProductIndex e d N hj
local notation "F" => originalNestedStageSecondFamily R D e d N he hd hj
local notation "L" => originalCyclicOutgoingFamily R D (e*d) N hp hjP

theorem originalNestedStage_direct_classifier :
    classifierAlgHom R (F) = classifierAlgHom R (L) :=
  cyclicNestedDegreeComparison_classifier R W e d N he hd hu A B hb

theorem originalNestedStage_direct_projectedFirst :
    (classifierProjectedSection R (F) (originalNestedStageHigherFirst R D e d N he hd hj)).val =
      (classifierProjectedSection R (L) (originalCyclicOutgoingFirst R D (e*d) N hp hjP)).val :=
  cyclicNestedDegreeComparison_projected_first R W e d N he hd hu A B hb

theorem originalNestedStage_direct_projectedSecond :
    (classifierProjectedSection R (F) (originalNestedStageHigherSecond R D e d N he hd hj)).val =
      (classifierProjectedSection R (L) (originalCyclicOutgoingSecond R D (e*d) N hp hjP)).val :=
  cyclicNestedDegreeComparison_projected_second R W e d N he hd hu A B hb

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalNestedStage_direct_classifier
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalNestedStage_direct_projectedFirst
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalNestedStage_direct_projectedSecond

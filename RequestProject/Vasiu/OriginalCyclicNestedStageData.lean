import RequestProject.Vasiu.OriginalCyclicOutgoingNativeInput
import RequestProject.Vasiu.NativeCyclicNestedDegreeHigherSections

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! SAME original-stage nested and direct cyclic families. Both use the
original ground algebra and actual stage native curve and sections. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic
variable (R : Type) [CommRing R] [IsNoetherianRing R]
variable {j : UnitDrinfeldLevel R} (D : OriginalPrescribedDrinfeldAlgebra R j)
local instance nestedStageNoetherian : IsNoetherianRing D.carrier :=
  originalPrescribedDrinfeldAlgebra_isNoetherian R D
local instance nestedStageGround : Algebra R D.carrier := outgoingSourceGroundAlgebra R D
variable (e d N : ℕ) [NeZero e] [NeZero d] [NeZero N] (he : 2 ≤ e) (hd : 2 ≤ d)
variable (hj : j.val=e*(3*(d*N)))
local notation "W" => originalStageNativeCurve R D
local notation "A" => originalStageNativeFirst R D
local notation "B" => originalStageNativeSecond R D
local notation "hu" => originalStageNative_cyclicUpper_isUnit R D e (d*N) hj
local notation "hb" => originalStageNative_cyclicUpper_basis R D e (d*N) hj

def originalNestedStageSecondFamily : OriginalMarkedFamily D.carrier :=
  cyclicNestedDegreeSecondFamily R W e d N he hd hu A B hb

def originalNestedStageDirectFamily : OriginalMarkedFamily D.carrier :=
  cyclicNestedDegreeDirectFamily W e d N he hd hu A B hb

def originalNestedStageHigherFirst : SchemeHomOver (𝟙 (Spec (CommRingCat.of D.carrier)))
    (originalNestedStageSecondFamily R D e d N he hd hj).family.hom :=
  cyclicNestedDegreeHigherFirst R W e d N he hd hu A B hb

def originalNestedStageHigherSecond : SchemeHomOver (𝟙 (Spec (CommRingCat.of D.carrier)))
    (originalNestedStageSecondFamily R D e d N he hd hj).family.hom :=
  cyclicNestedDegreeHigherSecond R W e d N he hd hu A B hb

def originalNestedStageDirectHigherFirst : SchemeHomOver (𝟙 (Spec (CommRingCat.of D.carrier)))
    (originalNestedStageDirectFamily R D e d N he hd hj).family.hom :=
  cyclicNestedDegreeDirectHigherFirst W e d N he hd hu A B hb

def originalNestedStageDirectHigherSecond : SchemeHomOver (𝟙 (Spec (CommRingCat.of D.carrier)))
    (originalNestedStageDirectFamily R D e d N he hd hj).family.hom :=
  cyclicNestedDegreeDirectHigherSecond W e d N he hd hu A B hb

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalNestedStageSecondFamily

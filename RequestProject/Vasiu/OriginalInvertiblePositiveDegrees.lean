import RequestProject.Vasiu.OriginalThreeDegreeRaiseComposition

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Positive natural degrees invertible in the ACTUAL coefficient algebra.
This is not an adelic or rational-unit group identification. -/
noncomputable section
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]

def originalInvertiblePositiveDegrees : Submonoid ℕ where
  carrier := {d | 0 < d ∧ IsUnit (d : CoordinateRing R)}
  one_mem' := ⟨by decide, by simpa only [Nat.cast_one] using! (isUnit_one : IsUnit (1 : CoordinateRing R))⟩
  mul_mem' ha hb := ⟨Nat.mul_pos ha.1 hb.1, by simpa only [Nat.cast_mul] using! ha.2.mul hb.2⟩

theorem originalPositiveDegree_two_le (a : originalInvertiblePositiveDegrees R) (h : a.val ≠ 1) :
    2 ≤ a.val := by
  have hp := a.property.1
  omega

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalInvertiblePositiveDegrees

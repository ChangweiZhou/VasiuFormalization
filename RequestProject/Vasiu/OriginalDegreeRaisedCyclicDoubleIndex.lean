import RequestProject.Vasiu.OriginalThreeDivisibleDegreeRaise

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Literal quotient-by-three arithmetic for the original degree-raised
index; no replacement cofinal system is used. -/
noncomputable section
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]
  (d : ℕ) (hd : 2 ≤ d) (hu : IsUnit (d : CoordinateRing R))

theorem originalThreeLevelDegreeRaise_div_three (i : ThreeDivisibleUnitDrinfeldLevel R) :
    (originalThreeLevelDegreeRaise R d hd hu i).val.val/3 = d*(i.val.val/3) := by
  rw [originalThreeLevelDegreeRaise_val]
  calc
    (d*i.val.val)/3 = (3*(d*(i.val.val/3)))/3 := by
      congr 1
      calc
        d*i.val.val = d*(3*(i.val.val/3)) :=
          congrArg (fun n => d*n) (originalThreeLevel_eq_three_mul_div R i)
        _ = _ := by ring
    _ = _ := by simp

theorem originalThreeLevelDegreeRaise_middleIndex (i : ThreeDivisibleUnitDrinfeldLevel R) :
    (originalThreeLevelDegreeRaise R d hd hu i).val.val = 3*(d*(i.val.val/3)) := by
  rw [originalThreeLevelDegreeRaise_val]
  exact (congrArg (fun n => d*n) (originalThreeLevel_eq_three_mul_div R i)).trans (by ring)

theorem originalThreeLevelDegreeRaise_doubleCyclicIndex (i : ThreeDivisibleUnitDrinfeldLevel R) :
    (originalThreeLevelDegreeRaise R d hd hu (originalThreeLevelDegreeRaise R d hd hu i)).val.val =
      d*(3*(d*(i.val.val/3))) := by
  rw [originalThreeLevelDegreeRaise_cyclicIndex,
    originalThreeLevelDegreeRaise_div_three]

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalThreeLevelDegreeRaise_div_three
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalThreeLevelDegreeRaise_middleIndex
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalThreeLevelDegreeRaise_doubleCyclicIndex

import RequestProject.Vasiu.OriginalThreeDivisibleDrinfeldLevels

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Multiplication of the ORIGINAL three-divisible invertible-level index.
This retains the full divisibility diagram; no sequence replaces it. -/
noncomputable section
open CategoryTheory
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]

def originalThreeLevelDegreeRaise (d : ℕ) (hd : 2 ≤ d)
    (hu : IsUnit (d : CoordinateRing R)) (i : ThreeDivisibleUnitDrinfeldLevel R) :
    ThreeDivisibleUnitDrinfeldLevel R :=
  ⟨⟨d*i.val.val,
    le_trans hd (Nat.le_mul_of_pos_right d (lt_of_lt_of_le (by decide : 0 < 2) i.val.two_le)),
    by simpa only [Nat.cast_mul] using! hu.mul i.val.isUnit⟩,
    dvd_mul_of_dvd_right i.property d⟩

theorem originalThreeLevelDegreeRaise_val (d : ℕ) (hd : 2 ≤ d)
    (hu : IsUnit (d : CoordinateRing R)) (i : ThreeDivisibleUnitDrinfeldLevel R) :
    (originalThreeLevelDegreeRaise R d hd hu i).val.val = d*i.val.val := rfl

theorem originalThreeLevelDegreeRaise_monotone (d : ℕ) (hd : 2 ≤ d)
    (hu : IsUnit (d : CoordinateRing R)) :
    Monotone (originalThreeLevelDegreeRaise R d hd hu) := by
  intro i j hij
  exact Nat.mul_dvd_mul_left d hij

theorem originalThreeLevel_le_degreeRaise (d : ℕ) (hd : 2 ≤ d)
    (hu : IsUnit (d : CoordinateRing R)) (i : ThreeDivisibleUnitDrinfeldLevel R) :
    i ≤ originalThreeLevelDegreeRaise R d hd hu i := dvd_mul_left i.val.val d

def originalThreeLevelDegreeRaiseFunctor (d : ℕ) (hd : 2 ≤ d)
    (hu : IsUnit (d : CoordinateRing R)) :
    ThreeDivisibleUnitDrinfeldLevel R ⥤ ThreeDivisibleUnitDrinfeldLevel R where
  obj := originalThreeLevelDegreeRaise R d hd hu
  map f := homOfLE (originalThreeLevelDegreeRaise_monotone R d hd hu (leOfHom f))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

 theorem originalThreeLevel_eq_three_mul_div (i : ThreeDivisibleUnitDrinfeldLevel R) :
    i.val.val = 3*(i.val.val/3) := by
  rw [Nat.mul_comm, Nat.div_mul_cancel i.property]

 theorem originalThreeLevel_div_three_pos (i : ThreeDivisibleUnitDrinfeldLevel R) :
    0 < i.val.val/3 := by
  have h := originalThreeLevel_eq_three_mul_div R i
  have hi := i.val.two_le
  omega

 theorem originalThreeLevel_div_three_neZero (i : ThreeDivisibleUnitDrinfeldLevel R) :
    NeZero (i.val.val/3) := ⟨Nat.ne_of_gt (originalThreeLevel_div_three_pos R i)⟩

 theorem originalThreeLevelDegreeRaise_cyclicIndex (d : ℕ) (hd : 2 ≤ d)
    (hu : IsUnit (d : CoordinateRing R)) (i : ThreeDivisibleUnitDrinfeldLevel R) :
    (originalThreeLevelDegreeRaise R d hd hu i).val.val = d*(3*(i.val.val/3)) := by
  rw [originalThreeLevelDegreeRaise_val,← originalThreeLevel_eq_three_mul_div]

 theorem originalThreeLevelDegreeRaise_order_cofinal (d : ℕ) (hd : 2 ≤ d)
    (hu : IsUnit (d : CoordinateRing R)) (i : ThreeDivisibleUnitDrinfeldLevel R) :
    ∃ j : ThreeDivisibleUnitDrinfeldLevel R, i ≤ originalThreeLevelDegreeRaise R d hd hu j :=
  ⟨i,originalThreeLevel_le_degreeRaise R d hd hu i⟩

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalThreeLevelDegreeRaise
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalThreeLevelDegreeRaise_monotone
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalThreeLevelDegreeRaiseFunctor
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalThreeLevel_eq_three_mul_div
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalThreeLevel_div_three_neZero
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalThreeLevelDegreeRaise_cyclicIndex
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalThreeLevelDegreeRaise_order_cofinal

import RequestProject.Vasiu.IntegralThreeTorsionCoordinates

/-! Integral reconstruction of the exact polynomial section formulas in
StandardModularFineLevelThreeSections. No rational scalar extension and no
inversion of 2 is used. All points live in the original CoordinateRing R. -/
noncomputable section
namespace VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections
open WeierstrassCurve
variable (R : Type) [CommRing R]
local notation "c" => cCoord R
local notation "b" => bCoord R
local notation "a1" => a1Coord R
local notation "a3" => a3Coord R
local notation "smoothFactor" => (a1Coord R ^ 3 - 27 * a3Coord R)
local notation "tParam" => tParameter R
local notation "xc" => xCoordinates R
local notation "yc" => yCoordinates R

theorem equation_0_false : yc 0 false ^ 2 + a1 * xc 0 * yc 0 false + a3 * yc 0 false = xc 0 ^ 3 := by
  rw [a1Coord_formula,a3_ct]
  simp only [xCoordinates,yCoordinates]
  linear_combination (0 : CoordinateRing R) * (tParam_relation R)

theorem equation_0_true : yc 0 true ^ 2 + a1 * xc 0 * yc 0 true + a3 * yc 0 true = xc 0 ^ 3 := by
  rw [a1Coord_formula,a3_ct]
  simp only [xCoordinates,yCoordinates]
  linear_combination (0 : CoordinateRing R) * (tParam_relation R)

theorem equation_1_false : yc 1 false ^ 2 + a1 * xc 1 * yc 1 false + a3 * yc 1 false = xc 1 ^ 3 := by
  rw [a1Coord_formula,a3_ct]
  simp only [xCoordinates,yCoordinates]
  linear_combination (-c ^ 3) * (tParam_relation R)

theorem equation_1_true : yc 1 true ^ 2 + a1 * xc 1 * yc 1 true + a3 * yc 1 true = xc 1 ^ 3 := by
  rw [a1Coord_formula,a3_ct]
  simp only [xCoordinates,yCoordinates]
  linear_combination (-c ^ 3) * (tParam_relation R)

theorem equation_2_false : yc 2 false ^ 2 + a1 * xc 2 * yc 2 false + a3 * yc 2 false = xc 2 ^ 3 := by
  rw [a1Coord_formula,a3_ct]
  simp only [xCoordinates,yCoordinates]
  linear_combination (-2 * c * tParam - 6 * c * tParam ^ 2 - 4 * c * tParam ^ 3
      - 7 * c ^ 2 * tParam - 7 * c ^ 2 * tParam ^ 2 - 8 * c ^ 3
      - 15 * c ^ 3 * tParam) * (tParam_relation R)

theorem equation_2_true : yc 2 true ^ 2 + a1 * xc 2 * yc 2 true + a3 * yc 2 true = xc 2 ^ 3 := by
  rw [a1Coord_formula,a3_ct]
  simp only [xCoordinates,yCoordinates]
  linear_combination (-c * tParam - 3 * c * tParam ^ 2 - 2 * c * tParam ^ 3
      - c ^ 2 - 7 * c ^ 2 * tParam - 7 * c ^ 2 * tParam ^ 2 - 5 * c ^ 3
      - 9 * c ^ 3 * tParam) * (tParam_relation R)

theorem equation_3_false : yc 3 false ^ 2 + a1 * xc 3 * yc 3 false + a3 * yc 3 false = xc 3 ^ 3 := by
  rw [a1Coord_formula,a3_ct]
  simp only [xCoordinates,yCoordinates]
  linear_combination (4 * c ^ 3 + 9 * c ^ 3 * tParam + 9 * c ^ 4
      + 27 * c ^ 6) * (tParam_relation R)

theorem equation_3_true : yc 3 true ^ 2 + a1 * xc 3 * yc 3 true + a3 * yc 3 true = xc 3 ^ 3 := by
  rw [a1Coord_formula,a3_ct]
  simp only [xCoordinates,yCoordinates]
  linear_combination (4 * c ^ 3 + 9 * c ^ 3 * tParam + 9 * c ^ 4
      + 27 * c ^ 6) * (tParam_relation R)

theorem sectionEquation (k : Fin 4) (s : Bool) :
    yc k s ^ 2 + a1 * xc k * yc k s + a3 * yc k s = xc k ^ 3 := by
  fin_cases k <;> cases s
  · exact equation_0_false R
  · exact equation_0_true R
  · exact equation_1_false R
  · exact equation_1_true R
  · exact equation_2_false R
  · exact equation_2_true R
  · exact equation_3_false R
  · exact equation_3_true R

theorem yc_add_yc (k : Fin 4) :
    yc k false + yc k true + a1 * xc k + a3 = 0 := by
  rw [a1Coord_formula, a3_ct]
  fin_cases k <;> simp only [xCoordinates, yCoordinates]
  · linear_combination (0 : CoordinateRing R) * (tParam_relation R)
  · linear_combination (0 : CoordinateRing R) * (tParam_relation R)
  · linear_combination c * (tParam_relation R)
  · linear_combination (0 : CoordinateRing R) * (tParam_relation R)


end VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections.equation_0_false
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections.equation_0_true
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections.equation_1_false
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections.equation_1_true
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections.equation_2_false
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections.equation_2_true
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections.equation_3_false
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections.equation_3_true
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections.sectionEquation
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections.yc_add_yc

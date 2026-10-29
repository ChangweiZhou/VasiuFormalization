import RequestProject.Vasiu.IntegralThreeTorsionCoordinates

/-! The two actual cleared secant certificates needed to label the eight
integral sections by P, Q, P+Q, P-Q and their negatives. No field extension,
rational specialization, division by 2, or full addition table is used. -/
noncomputable section
namespace VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections
variable (R : Type) [CommRing R]
local notation "c" => cCoord R
local notation "t" => tParameter R
local notation "a1" => a1Coord R
local notation "a3" => a3Coord R
local notation "x" => xCoordinates R
local notation "y" => yCoordinates R

theorem plus_secant_x :
    (x 2 + x 0 + x 1) * (x 0 - x 1)^2 =
      (y 0 false - y 1 false)^2 +
        a1 * (y 0 false - y 1 false) * (x 0 - x 1) := by
  simp only [xCoordinates, yCoordinates, a1Coord_formula]
  ring

theorem plus_secant_y :
    (y 2 false + a1*x 2 + a3 + y 0 false) * (x 0 - x 1) =
      -((y 0 false - y 1 false) * (x 2 - x 0)) := by
  simp only [xCoordinates, yCoordinates, a1Coord_formula, a3_ct]
  linear_combination -2*c^2 * tParam_relation R

theorem minus_secant_x :
    (x 3 + x 0 + x 1) * (x 0 - x 1)^2 =
      (y 0 false - y 1 true)^2 +
        a1 * (y 0 false - y 1 true) * (x 0 - x 1) := by
  simp only [xCoordinates, yCoordinates, a1Coord_formula]
  linear_combination -3*c^4 * tParam_relation R

theorem minus_secant_y :
    (y 3 false + a1*x 3 + a3 + y 0 false) * (x 0 - x 1) =
      -((y 0 false - y 1 true) * (x 3 - x 0)) := by
  simp only [xCoordinates, yCoordinates, a1Coord_formula, a3_ct]
  linear_combination 3*c^3 * tParam_relation R

end VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections.plus_secant_x
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections.plus_secant_y
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections.minus_secant_x
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections.minus_secant_y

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

theorem xc_zero : xc 0 = 0 := rfl

theorem xc_one_isUnit : IsUnit (xc 1) := (cCoord_isUnit R)

theorem xc_two_mul : xc 2 * (3 * c * tParam) = a3 := by
  rw [a3_ct]; simp only [xCoordinates]
  linear_combination (c * tParam + 3 * c ^ 2) * (tParam_relation R)

theorem xc_three_mul : xc 3 * (1 + tParam) = a3 := by
  rw [a3_ct]; simp only [xCoordinates]
  linear_combination (-c) * (tParam_relation R)

theorem xc_two_sub_one_mul :
    (xc 2 - xc 1) * (3 - 18 * c - 54 * c * tParam - 54 * c ^ 2
      - 81 * c ^ 2 * tParam) = smoothFactor := by
  rw [smoothFactor_ct]; simp only [xCoordinates]
  linear_combination (1 - 6 * c - 18 * c * tParam - 72 * c ^ 2
    - 27 * c ^ 2 * tParam - 81 * c ^ 3) * (tParam_relation R)

theorem xc_three_sub_one_mul :
    (xc 3 - xc 1) * (-1 - 3 * tParam - 12 * c - 18 * c * tParam - 9 * c ^ 2)
      = c * smoothFactor := by
  rw [smoothFactor_ct]; simp only [xCoordinates]
  linear_combination (3 * c + 18 * c ^ 2) * (tParam_relation R)

theorem xc_three_sub_two_mul :
    (xc 3 - xc 2) * (3 * c * tParam + 18 * c ^ 2 + 36 * c ^ 2 * tParam
      + 27 * c ^ 3 + 27 * c ^ 3 * tParam) = a3 * smoothFactor := by
  rw [smoothFactor_ct, a3_ct]; simp only [xCoordinates]
  linear_combination (-(c * tParam) - 12 * c ^ 2 - 12 * c ^ 2 * tParam
    - 81 * c ^ 3 - 9 * c ^ 3 * tParam - 54 * c ^ 4
    + 9 * c ^ 2 + 54 * c ^ 3 + 81 * c ^ 4) * (tParam_relation R)

theorem yc_diff_zero_mul : (yc 0 false - yc 0 true) * 1 = a3 := by
  rw [a3_ct]; simp only [yCoordinates]
  linear_combination (0 : CoordinateRing R) * (tParam_relation R)

theorem yc_diff_one_mul :
    (yc 1 false - yc 1 true) * (3 * tParam + 18 * c + 36 * c * tParam
      + 27 * c ^ 2 + 27 * c ^ 2 * tParam) = c * smoothFactor := by
  rw [smoothFactor_ct]; simp only [yCoordinates]
  linear_combination (c + 9 * c ^ 2 - 27 * c ^ 3 - 27 * c ^ 4) * (tParam_relation R)

theorem yc_diff_two_mul :
    (yc 2 false - yc 2 true) * (6 * c + 9 * c * tParam + 18 * c ^ 2
      - 27 * c ^ 3 - 81 * c ^ 3 * tParam) = a3 * smoothFactor := by
  rw [smoothFactor_ct, a3_ct]; simp only [yCoordinates]
  linear_combination (-7 * c * tParam - 6 * c * tParam ^ 2 - 6 * c ^ 2
    - 12 * c ^ 2 * tParam - 27 * c ^ 3 + 45 * c ^ 3 * tParam
    + 54 * c ^ 3 * tParam ^ 2 + 162 * c ^ 5
    + 9 * c ^ 2 + 54 * c ^ 3 + 81 * c ^ 4) * (tParam_relation R)

theorem yc_diff_three_mul :
    (yc 3 false - yc 3 true) * (-2 - 3 * tParam - 6 * c + 9 * c ^ 2
      + 27 * c ^ 2 * tParam) = a3 * smoothFactor := by
  rw [smoothFactor_ct, a3_ct]; simp only [yCoordinates]
  linear_combination (2 * c - 36 * c ^ 3 + 162 * c ^ 5
    + 9 * c ^ 2 + 54 * c ^ 3 + 81 * c ^ 4) * (tParam_relation R)

/-- The two `y`-coordinates over each `x`-coordinate differ by a unit: no
three-torsion section is two-torsion. -/
theorem yc_sub_isUnit (k : Fin 4) : IsUnit (yc k false - yc k true) := by
  fin_cases k
  · exact isUnit_of_mul_isUnit_left ((yc_diff_zero_mul R) ▸ (a3Coord_isUnit R))
  · exact isUnit_of_mul_isUnit_left
      ((yc_diff_one_mul R) ▸ (cCoord_isUnit R).mul (smoothFactor_isUnit R))
  · exact isUnit_of_mul_isUnit_left
      ((yc_diff_two_mul R) ▸ (a3Coord_isUnit R).mul (smoothFactor_isUnit R))
  · exact isUnit_of_mul_isUnit_left
      ((yc_diff_three_mul R) ▸ (a3Coord_isUnit R).mul (smoothFactor_isUnit R))

/-- All six differences of the four `x`-coordinates are units: the three-torsion
subscheme is étale over the base. -/
theorem xc_sub_isUnit {k j : Fin 4} (h : k ≠ j) : IsUnit (xc k - xc j) := by
  have hsymm : ∀ u v : CoordinateRing R, IsUnit (u - v) → IsUnit (v - u) := by
    intro u v hu; simpa only [neg_sub] using! hu.neg
  have h01 : IsUnit (xc 1 - xc 0) := by
    rw [xc_zero, sub_zero]; exact (cCoord_isUnit R)
  have h02 : IsUnit (xc 2 - xc 0) := by
    rw [xc_zero, sub_zero]
    exact isUnit_of_mul_isUnit_left ((xc_two_mul R) ▸ (a3Coord_isUnit R))
  have h03 : IsUnit (xc 3 - xc 0) := by
    rw [xc_zero, sub_zero]
    exact isUnit_of_mul_isUnit_left ((xc_three_mul R) ▸ (a3Coord_isUnit R))
  have h12 : IsUnit (xc 2 - xc 1) :=
    isUnit_of_mul_isUnit_left ((xc_two_sub_one_mul R) ▸ (smoothFactor_isUnit R))
  have h13 : IsUnit (xc 3 - xc 1) :=
    isUnit_of_mul_isUnit_left
      ((xc_three_sub_one_mul R) ▸ (cCoord_isUnit R).mul (smoothFactor_isUnit R))
  have h23 : IsUnit (xc 3 - xc 2) :=
    isUnit_of_mul_isUnit_left
      ((xc_three_sub_two_mul R) ▸ (a3Coord_isUnit R).mul (smoothFactor_isUnit R))
  fin_cases k <;> fin_cases j <;>
    first
      | exact absurd rfl h
      | exact h01 | exact h02 | exact h03 | exact h12 | exact h13 | exact h23
      | exact hsymm _ _ h01 | exact hsymm _ _ h02 | exact hsymm _ _ h03
      | exact hsymm _ _ h12 | exact hsymm _ _ h13 | exact hsymm _ _ h23


end VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections.xc_zero
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections.xc_one_isUnit
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections.xc_two_mul
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections.xc_three_mul
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections.xc_two_sub_one_mul
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections.xc_three_sub_one_mul
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections.xc_three_sub_two_mul
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections.yc_diff_zero_mul
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections.yc_diff_one_mul
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections.yc_diff_two_mul
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections.yc_diff_three_mul
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections.yc_sub_isUnit
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections.xc_sub_isUnit

import RequestProject.Vasiu.StandardModularUniversalCoordinateMarking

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

def cInverse : CoordinateRing R := ↑((cCoord_isUnit R).unit⁻¹)
local notation "cInv" => cInverse R

theorem c_mul_cInv : c * cInv = 1 :=
  (cCoord_isUnit R).mul_val_inv

def tParameter : CoordinateRing R := b * cInv
local notation "tParam" => tParameter R

theorem c_mul_tParam : c * tParam = b := by
  calc
    c * tParam = b * (c * cInv) := by unfold tParameter; ring
    _ = b := by rw [c_mul_cInv,mul_one]

theorem b_eq_c_mul_tParam : b = c * tParam := (c_mul_tParam R).symm

theorem tParam_relation : 3 * tParam ^ 2 + 3 * tParam + 1 = 0 := by
  refine ((cCoord_isUnit R).pow 2).mul_right_eq_zero.mp ?_
  have h : c ^ 2 * (3 * tParam ^ 2 + 3 * tParam + 1) =
      3 * (c * tParam)^2 + 3 * (c * tParam) * c + c^2 := by ring
  rw [h,c_mul_tParam]
  linear_combination cCoord_sq R

theorem a3_ct : a3 = -(c * tParam) - 3*c^2 - 3*c^2*tParam := by
  rw [a3Coord_formula,b_eq_c_mul_tParam]; ring

theorem smoothFactor_ct : smoothFactor = -1 + 9*c + 27*c*tParam + 54*c^2
    + 81*c^2*tParam + 27*c^3 := by
  rw [a1Coord_formula,a3_ct]; ring

def xCoordinates : Fin 4 → CoordinateRing R
  | 0 => 0
  | 1 => c
  | 2 => tParam + tParam ^ 2 + 2 * c + 3 * c * tParam
  | 3 => -c - 3 * c * tParam - 3 * c ^ 2

/-- The two `y`-coordinates lying over each `x`-coordinate; `yc k false` is the
"positive" section and `yc k true` its negative. -/
def yCoordinates : Fin 4 → Bool → CoordinateRing R
  | 0, false => 0
  | 0, true => c * tParam + 3 * c ^ 2 + 3 * c ^ 2 * tParam
  | 1, false => c + c * tParam
  | 1, true => 3 * c ^ 2 * tParam
  | 2, false => -tParam ^ 2 - tParam ^ 3 + 2 * c + 2 * c * tParam
      - 3 * c ^ 2 - 6 * c ^ 2 * tParam
  | 2, true => tParam + 2 * tParam ^ 2 + tParam ^ 3 + c + 2 * c * tParam
  | 3, false => -c - 2 * c * tParam + 6 * c ^ 2 * tParam + 9 * c ^ 3
      + 9 * c ^ 3 * tParam
  | 3, true => 3 * c ^ 2 + 6 * c ^ 2 * tParam - 9 * c ^ 3 * tParam


end VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections.c_mul_cInv
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections.c_mul_tParam
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections.tParam_relation
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections.a3_ct
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections.smoothFactor_ct
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections.xCoordinates
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections.yCoordinates

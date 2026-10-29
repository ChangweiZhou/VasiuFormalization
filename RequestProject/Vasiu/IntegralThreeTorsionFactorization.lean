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

theorem psi_e1 : a1 ^ 2 + 3 * (xc 1 + xc 2 + xc 3) = 0 := by
  rw [a1Coord_formula]; simp only [xCoordinates]
  linear_combination (1 : CoordinateRing R) * (tParam_relation R)

theorem psi_e2 : xc 1 * xc 2 + xc 1 * xc 3 + xc 2 * xc 3 = a1 * a3 := by
  rw [a1Coord_formula, a3_ct]; simp only [xCoordinates]
  linear_combination (-(c * tParam) - 4 * c ^ 2) * (tParam_relation R)

theorem psi_e3 : xc 1 * xc 2 * xc 3 = -a3 ^ 2 := by
  rw [a3_ct]; simp only [xCoordinates]
  linear_combination (-(c ^ 2 * tParam) - 2 * c ^ 3 + 3 * c ^ 4)
    * (tParam_relation R)

/-- The three-division polynomial of the universal family splits completely
into the four `x`-coordinates of the universal sections. -/
theorem psiThree_factor (X : CoordinateRing R) :
    (universalCurve R).Ψ₃.eval X
      = 3 * (X - xc 0) * (X - xc 1) * (X - xc 2) * (X - xc 3) := by
  have hb : (universalCurve R).Ψ₃.eval X
      = 3 * X ^ 4 + a1 ^ 2 * X ^ 3 + 3 * (a1 * a3) * X ^ 2
        + 3 * a3 ^ 2 * X := by
    simp only [WeierstrassCurve.Ψ₃, universalCurve, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat]
    ring
  rw [hb, show xCoordinates R 0 = 0 from rfl]
  linear_combination (X ^ 3) * (psi_e1 R) - (3 * X ^ 2) * (psi_e2 R)
    + (3 * X) * (psi_e3 R)

end VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections.psi_e1
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections.psi_e2
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections.psi_e3
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections.psiThree_factor

import RequestProject.Vasiu.StandardModularIntegralUniversalCurve
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The actual B-Jacobian of the original coefficient presentation is a unit
when 3 is a unit in the ground ring. This concerns the moduli coefficient
scheme, not the elliptic family over it. -/
noncomputable section
namespace VasiuICM.StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]

def coefficientJacobianBase : AffineRing R :=
  -3 * cBase R * (2 * bBase R + cBase R)

def coefficientJacobian : CoordinateRing R :=
  algebraMap (AffineRing R) (CoordinateRing R) (coefficientJacobianBase R)

theorem coefficient_cCoord_isUnit : IsUnit (cCoord R) := by
  have h := denominator_isUnit R
  simp only [denominatorBase,map_mul] at h
  exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left h)

theorem coefficientJacobian_formula :
    coefficientJacobian R = -3 * cCoord R * (2 * bCoord R + cCoord R) := by
  simp only [coefficientJacobian,coefficientJacobianBase,bCoord,cCoord,
    map_mul,map_add,map_neg,map_ofNat]

theorem coefficientJacobian_square :
    coefficientJacobian R ^ 2 = -3 * cCoord R ^ 4 := by
  rw [coefficientJacobian_formula]
  linear_combination -12 * cCoord R * coord_relation R

theorem coefficientJacobian_isUnit (h3 : IsUnit (3 : R)) :
    IsUnit (coefficientJacobian R) := by
  have h3' : IsUnit (3 : CoordinateRing R) := by
    simpa only [map_ofNat] using! h3.map (algebraMap R (CoordinateRing R))
  have hd : IsUnit (coefficientJacobian R ^ 2) := by
    rw [coefficientJacobian_square]
    exact h3'.neg.mul ((coefficient_cCoord_isUnit R).pow 4)
  exact isUnit_of_mul_isUnit_left (by simpa only [pow_two] using! hd)

end VasiuICM.StandardModularIntegralLevelThree
#print axioms VasiuICM.StandardModularIntegralLevelThree.coefficientJacobian_square
#print axioms VasiuICM.StandardModularIntegralLevelThree.coefficientJacobian_isUnit

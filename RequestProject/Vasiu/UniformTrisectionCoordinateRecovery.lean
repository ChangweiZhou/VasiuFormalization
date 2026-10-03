import RequestProject.Vasiu.UniformTrisectionStep

/-! # Recovering the actual Kummer generators from the trisection coordinates

These polynomial identities retain the existing Xp/Yp formulas. Their
purpose is to prove surjectivity of the canonical marked-fibre algebra map,
not to choose an unrelated isomorphism between modules of equal rank.
-/
noncomputable section
namespace VasiuICM.UniformTrisection
open PolyNormalForm TripleFormula
variable {S : Type*} [CommRing S]

def recoveryX0 (al w u t : S) : S :=
  al * t - al * u + t ^ 2 + t * u + u ^ 2

def recoveryX1 (al w u t : S) : S :=
  -t * w - t - u * w

def recoveryX2 (al w u t : S) : S :=
  al ^ 3 + al ^ 2 * t * w + al ^ 2 * u * w + al ^ 2 * u - al * t ^ 2 * w - al * t ^ 2 + al * t * u + al * u ^ 2 * w - 1

def recoveryY0 (al w u t : S) : S :=
  al ^ 3 + 3 * al ^ 2 * u + 3 * al * t * u - 3 * al * u ^ 2 + 3 * t ^ 2 * u + 3 * t * u ^ 2 + 3 * u ^ 3 - 1

def recoveryY1 (al w u t : S) : S :=
  3 * al * u * w - 2 * t ^ 2 * w - t ^ 2 - 2 * t * u * w - t * u - 2 * u ^ 2 * w - u ^ 2

def recoveryY2 (al w u t : S) : S :=
  -al ^ 4 * w - 2 * al ^ 4 - al ^ 3 * t * w + al ^ 3 * t - 2 * al ^ 3 * u * w - al ^ 3 * u + 2 * al ^ 2 * t ^ 2 * w + al ^ 2 * t ^ 2 - al ^ 2 * t * u * w - 2 * al ^ 2 * t * u - al ^ 2 * u ^ 2 * w + al ^ 2 * u ^ 2 + al * w + 2 * al + t * w - t - u * w - 2 * u

theorem xP_recovery_coefficients (al w u t v : S) :
    xP al w u t v = recoveryX0 al w u t + recoveryX1 al w u t * v +
      recoveryX2 al w u t * v ^ 2 := by
  simp only [xP, Xp, ev5, ev4, ev3, ev2, ev1, peval,
    recoveryX0, recoveryX1, recoveryX2]
  push_cast
  ring

theorem yP_recovery_coefficients (al w u t v : S) :
    yP al w u t v = recoveryY0 al w u t + recoveryY1 al w u t * v +
      recoveryY2 al w u t * v ^ 2 := by
  simp only [yP, Yp, ev5, ev4, ev3, ev2, ev1, peval,
    recoveryY0, recoveryY1, recoveryY2]
  push_cast
  ring

def recoveryDet (al w u t : S) : S :=
  recoveryX1 al w u t * recoveryY2 al w u t - recoveryX2 al w u t * recoveryY1 al w u t

/-- The second generator's determinant factors into the actual unit factors. -/
theorem recoveryDet_factor (al w u t : S) (hw : w ^ 2 + w + 1 = 0)
    (ht : t ^ 3 = u ^ 3 + 3 * al * u * t + (al ^ 3 - 1)) :
    recoveryDet al w u t =
      (al ^ 3 - 1) * (t - u - al) * (w - 1) * (t - w ^ 2 * u - al * w) := by
  have ht0 : t ^ 3 - u ^ 3 - 3 * al * u * t - al ^ 3 + 1 = 0 := by linear_combination ht
  unfold recoveryDet recoveryX1 recoveryY2 recoveryX2 recoveryY1
  linear_combination (-al ^ 5 + 2 * al ^ 4 * t - al ^ 4 * u * w + 2 * al ^ 4 * u + al ^ 3 * t ^ 2 + al ^ 3 * t * u * w - 2 * al ^ 3 * t * u - al ^ 3 * u ^ 2 * w + al ^ 3 * u ^ 2 + 6 * al ^ 2 * t ^ 2 * u + 6 * al ^ 2 * t * u ^ 2 + al ^ 2 - 2 * al * t ^ 4 - 2 * al * t ^ 3 * u + 2 * al * t * u ^ 3 - 2 * al * t + 2 * al * u ^ 4 + al * u * w - 2 * al * u - t ^ 2 - t * u * w + 2 * t * u + u ^ 2 * w - u ^ 2) * hw + (-2 * al ^ 2 * w - al ^ 2 - al * t * w + al * t + al * u * w + 2 * al * u) * ht0

/-- No determinant-unit premise is added to the trisection interface. -/
theorem recoveryDet_isUnit (al w u t : S) (h3 : IsUnit (3 : S))
    (hA : IsUnit (al ^ 3 - 1)) (hw : w ^ 2 + w + 1 = 0)
    (ht : t ^ 3 = u ^ 3 + 3 * al * u * t + (al ^ 3 - 1)) :
    IsUnit (recoveryDet al w u t) := by
  have hp : IsUnit ((t - u - al) * (t - w * u - al * w ^ 2) *
      (t - w ^ 2 * u - al * w)) := by
    rw [L_prod hw ht]
    exact isUnit_neg_one
  have h1 := isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hp)
  have h2 := isUnit_of_mul_isUnit_right hp
  have hw1 : (w - 1) * (-(w + 2)) = 3 := by linear_combination -hw
  have hwm : IsUnit (w - 1) := isUnit_of_mul_isUnit_left (hw1.symm ▸ h3)
  rw [recoveryDet_factor al w u t hw ht]
  exact ((hA.mul h1).mul hwm).mul h2

/-- The linear combination recovers v through the actual coordinate formulas. -/
theorem recoveryV_numerator (al w u t v : S) :
    recoveryY2 al w u t * (xP al w u t v - recoveryX0 al w u t) -
      recoveryX2 al w u t * (yP al w u t v - recoveryY0 al w u t) =
        recoveryDet al w u t * v := by
  rw [xP_recovery_coefficients, yP_recovery_coefficients]
  unfold recoveryDet
  ring

/-- The first generator is read off the actual isogeny-image coordinates. -/
theorem recoveryU_numerator (al w u t v : S) (hw : w ^ 2 + w + 1 = 0)
    (ht : t ^ 3 = u ^ 3 + 3 * al * u * t + (al ^ 3 - 1))
    (hv : v ^ 3 = rad al w u t) :
    ynum al (xP al w u t v) (yP al w u t v) -
        4 * (al ^ 3 - 1) * xP al w u t v ^ 3 =
      u * psi3 (3 * al) (al ^ 3 - 1) (xP al w u t v) := by
  rw [phiY hw ht hv, psi3_eq, phiX hw ht hv]
  unfold yq xq
  ring

/-- The first recovered numerator cubes to the actual tripling Y numerator. -/
theorem recoveryU_cube (al x y : S)
    (h : y ^ 2 + 3 * al * x * y + (al ^ 3 - 1) * y = x ^ 3) :
    (ynum al x y - 4 * (al ^ 3 - 1) * x ^ 3) ^ 3 =
      omegaPoly (3 * al) (al ^ 3 - 1) x y := by
  simp only [ynum, omegaPoly, OMEGA, TripleFormula.ev4, TripleFormula.ev3,
    TripleFormula.ev2, TripleFormula.ev1, peval]
  push_cast
  linear_combination (-(-2 * al ^ 6 - 3 * al ^ 4 * x + 4 * al ^ 3 + 3 * al * x + x ^ 3 - 2) ^ 2 * (al ^ 9 + 9 * al ^ 7 * x + 2 * al ^ 6 * y - 3 * al ^ 6 + 18 * al ^ 5 * x ^ 2 + 3 * al ^ 4 * x * y - 18 * al ^ 4 * x + 13 * al ^ 3 * x ^ 3 - 4 * al ^ 3 * y + 3 * al ^ 3 - 18 * al ^ 2 * x ^ 2 + 3 * al * x ^ 4 - 3 * al * x * y + 9 * al * x - x ^ 3 * y - 13 * x ^ 3 + 2 * y - 1)) * h

end VasiuICM.UniformTrisection
#print axioms VasiuICM.UniformTrisection.recoveryDet_factor
#print axioms VasiuICM.UniformTrisection.recoveryDet_isUnit
#print axioms VasiuICM.UniformTrisection.recoveryU_numerator
#print axioms VasiuICM.UniformTrisection.recoveryV_numerator

#print axioms VasiuICM.UniformTrisection.recoveryU_cube

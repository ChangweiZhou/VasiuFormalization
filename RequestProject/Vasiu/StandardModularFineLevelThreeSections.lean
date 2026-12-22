import RequestProject.Vasiu.StandardModularFineLevelThreeTorsion

/-!
# The nine universal three-torsion sections of the fine level-three family

Over the fine level-three coordinate ring `R = CoordinateRing` the universal
Weierstrass equation

`Y² + a₁XY + a₃Y = X³`,  `a₁ = 3C - 1`,  `a₃ = -3C² - B - 3BC`

has *all* of its three-torsion given by sections of `Spec R`.  This module
writes those sections down explicitly and proves the facts that make the
three-torsion subscheme finite étale of rank nine over the base:

* the four `x`-coordinates `xc 0, …, xc 3` are pairwise congruent modulo units,
  i.e. all their differences are units of `R`;
* the two `y`-coordinates over each `x`-coordinate differ by a unit;
* every one of the eight affine sections satisfies the Weierstrass equation;
* the three-division polynomial factors completely:
  `Ψ₃ = 3 X (X - xc 1) (X - xc 2) (X - xc 3)`.

The computations are organized through the element `t = B/C`, which satisfies
the single relation `3t² + 3t + 1 = 0`; all nine sections have coordinates that
are *integral* polynomials in `C` and `t`.
-/

namespace VasiuICM
namespace StandardModularFineLevelThreeScheme

open WeierstrassCurve

noncomputable section

-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 200000

/-! ## The parameter `t = B / C` -/

/-- The inverse of the unit `C`. -/
def cInv : CoordinateRing := ((c_isUnit.unit)⁻¹ : CoordinateRingˣ)

@[simp] theorem c_mul_cInv : c * cInv = 1 := by
  have h : (c_isUnit.unit : CoordinateRing) = c := rfl
  simpa only [cInv, h, Units.val_mul, Units.val_one] using! congrArg (fun u : CoordinateRingˣ => (u : CoordinateRing))
    (mul_inv_cancel (c_isUnit.unit))

/-- The parameter `t = B / C` of the fine level-three ring. -/
def tParam : CoordinateRing := b * cInv

theorem c_mul_tParam : c * tParam = b := by
  have : c * (b * cInv) = b * (c * cInv) := by ring
  rw [tParam, this, c_mul_cInv, mul_one]

theorem b_eq_c_mul_tParam : b = c * tParam := c_mul_tParam.symm

/-- The single relation satisfied by `t = B/C`. -/
theorem tParam_relation : 3 * tParam ^ 2 + 3 * tParam + 1 = 0 := by
  refine (c_isUnit.pow 2).mul_right_eq_zero.mp ?_
  have h : c ^ 2 * (3 * tParam ^ 2 + 3 * tParam + 1)
      = 3 * (c * tParam) ^ 2 + 3 * (c * tParam) * c + c ^ 2 := by ring
  rw [h, c_mul_tParam]
  exact quadratic_relation

theorem tParam_isUnit : IsUnit tParam := by
  have h : IsUnit (c * tParam) := by rw [c_mul_tParam]; exact b_isUnit
  exact isUnit_of_mul_isUnit_right h

theorem a3_ct : a3 = -(c * tParam) - 3 * c ^ 2 - 3 * c ^ 2 * tParam := by
  rw [a3_formula, b_eq_c_mul_tParam]; ring

theorem smoothFactor_ct :
    smoothFactor = -1 + 9 * c + 27 * c * tParam + 54 * c ^ 2
      + 81 * c ^ 2 * tParam + 27 * c ^ 3 := by
  rw [← a1_cube_sub_27_a3, a1_formula, a3_ct]; ring

/-! ## The four `x`-coordinates and eight `y`-coordinates -/

/-- The four `x`-coordinates of the affine three-torsion sections. -/
def xc : Fin 4 → CoordinateRing
  | 0 => 0
  | 1 => c
  | 2 => tParam + tParam ^ 2 + 2 * c + 3 * c * tParam
  | 3 => -c - 3 * c * tParam - 3 * c ^ 2

/-- The two `y`-coordinates lying over each `x`-coordinate; `yc k false` is the
"positive" section and `yc k true` its negative. -/
def yc : Fin 4 → Bool → CoordinateRing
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

/-! ## The sections lie on the universal curve -/

/-- Every affine three-torsion section satisfies the universal Weierstrass
equation. -/
theorem sectionEquation (k : Fin 4) (s : Bool) :
    universalCurve.toAffine.Equation (xc k) (yc k s) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  show (yc k s) ^ 2 + a1 * xc k * yc k s + a3 * yc k s
    = (xc k) ^ 3 + 0 * (xc k) ^ 2 + 0 * xc k + 0
  rw [a1_formula, a3_ct]
  fin_cases k <;> cases s <;> simp only [xc, yc]
  · linear_combination (0 : CoordinateRing) * tParam_relation
  · linear_combination (0 : CoordinateRing) * tParam_relation
  · linear_combination (-c ^ 3) * tParam_relation
  · linear_combination (-c ^ 3) * tParam_relation
  · linear_combination (-2 * c * tParam - 6 * c * tParam ^ 2 - 4 * c * tParam ^ 3
      - 7 * c ^ 2 * tParam - 7 * c ^ 2 * tParam ^ 2 - 8 * c ^ 3
      - 15 * c ^ 3 * tParam) * tParam_relation
  · linear_combination (-c * tParam - 3 * c * tParam ^ 2 - 2 * c * tParam ^ 3
      - c ^ 2 - 7 * c ^ 2 * tParam - 7 * c ^ 2 * tParam ^ 2 - 5 * c ^ 3
      - 9 * c ^ 3 * tParam) * tParam_relation
  · linear_combination (4 * c ^ 3 + 9 * c ^ 3 * tParam + 9 * c ^ 4
      + 27 * c ^ 6) * tParam_relation
  · linear_combination (4 * c ^ 3 + 9 * c ^ 3 * tParam + 9 * c ^ 4
      + 27 * c ^ 6) * tParam_relation

/-- The two `y`-coordinates over a common `x`-coordinate are exchanged by the
Weierstrass involution. -/
theorem yc_add_yc (k : Fin 4) :
    yc k false + yc k true + a1 * xc k + a3 = 0 := by
  rw [a1_formula, a3_ct]
  fin_cases k <;> simp only [xc, yc]
  · linear_combination (0 : CoordinateRing) * tParam_relation
  · linear_combination (0 : CoordinateRing) * tParam_relation
  · linear_combination c * tParam_relation
  · linear_combination (0 : CoordinateRing) * tParam_relation

/-! ## All differences of the section coordinates are units -/

theorem xc_zero : xc 0 = 0 := rfl

theorem xc_one_isUnit : IsUnit (xc 1) := c_isUnit

theorem xc_two_mul : xc 2 * (3 * c * tParam) = a3 := by
  rw [a3_ct]; simp only [xc]
  linear_combination (c * tParam + 3 * c ^ 2) * tParam_relation

theorem xc_three_mul : xc 3 * (1 + tParam) = a3 := by
  rw [a3_ct]; simp only [xc]
  linear_combination (-c) * tParam_relation

theorem xc_two_sub_one_mul :
    (xc 2 - xc 1) * (3 - 18 * c - 54 * c * tParam - 54 * c ^ 2
      - 81 * c ^ 2 * tParam) = smoothFactor := by
  rw [smoothFactor_ct]; simp only [xc]
  linear_combination (1 - 6 * c - 18 * c * tParam - 72 * c ^ 2
    - 27 * c ^ 2 * tParam - 81 * c ^ 3) * tParam_relation

theorem xc_three_sub_one_mul :
    (xc 3 - xc 1) * (-1 - 3 * tParam - 12 * c - 18 * c * tParam - 9 * c ^ 2)
      = c * smoothFactor := by
  rw [smoothFactor_ct]; simp only [xc]
  linear_combination (3 * c + 18 * c ^ 2) * tParam_relation

theorem xc_three_sub_two_mul :
    (xc 3 - xc 2) * (3 * c * tParam + 18 * c ^ 2 + 36 * c ^ 2 * tParam
      + 27 * c ^ 3 + 27 * c ^ 3 * tParam) = a3 * smoothFactor := by
  rw [smoothFactor_ct, a3_ct]; simp only [xc]
  linear_combination (-(c * tParam) - 12 * c ^ 2 - 12 * c ^ 2 * tParam
    - 81 * c ^ 3 - 9 * c ^ 3 * tParam - 54 * c ^ 4
    + 9 * c ^ 2 + 54 * c ^ 3 + 81 * c ^ 4) * tParam_relation

theorem yc_diff_zero_mul : (yc 0 false - yc 0 true) * 1 = a3 := by
  rw [a3_ct]; simp only [yc]
  linear_combination (0 : CoordinateRing) * tParam_relation

theorem yc_diff_one_mul :
    (yc 1 false - yc 1 true) * (3 * tParam + 18 * c + 36 * c * tParam
      + 27 * c ^ 2 + 27 * c ^ 2 * tParam) = c * smoothFactor := by
  rw [smoothFactor_ct]; simp only [yc]
  linear_combination (c + 9 * c ^ 2 - 27 * c ^ 3 - 27 * c ^ 4) * tParam_relation

theorem yc_diff_two_mul :
    (yc 2 false - yc 2 true) * (6 * c + 9 * c * tParam + 18 * c ^ 2
      - 27 * c ^ 3 - 81 * c ^ 3 * tParam) = a3 * smoothFactor := by
  rw [smoothFactor_ct, a3_ct]; simp only [yc]
  linear_combination (-7 * c * tParam - 6 * c * tParam ^ 2 - 6 * c ^ 2
    - 12 * c ^ 2 * tParam - 27 * c ^ 3 + 45 * c ^ 3 * tParam
    + 54 * c ^ 3 * tParam ^ 2 + 162 * c ^ 5
    + 9 * c ^ 2 + 54 * c ^ 3 + 81 * c ^ 4) * tParam_relation

theorem yc_diff_three_mul :
    (yc 3 false - yc 3 true) * (-2 - 3 * tParam - 6 * c + 9 * c ^ 2
      + 27 * c ^ 2 * tParam) = a3 * smoothFactor := by
  rw [smoothFactor_ct, a3_ct]; simp only [yc]
  linear_combination (2 * c - 36 * c ^ 3 + 162 * c ^ 5
    + 9 * c ^ 2 + 54 * c ^ 3 + 81 * c ^ 4) * tParam_relation

/-- The two `y`-coordinates over each `x`-coordinate differ by a unit: no
three-torsion section is two-torsion. -/
theorem yc_sub_isUnit (k : Fin 4) : IsUnit (yc k false - yc k true) := by
  fin_cases k
  · exact isUnit_of_mul_isUnit_left (yc_diff_zero_mul ▸ a3_isUnit)
  · exact isUnit_of_mul_isUnit_left
      (yc_diff_one_mul ▸ c_isUnit.mul smoothFactor_isUnit)
  · exact isUnit_of_mul_isUnit_left
      (yc_diff_two_mul ▸ a3_isUnit.mul smoothFactor_isUnit)
  · exact isUnit_of_mul_isUnit_left
      (yc_diff_three_mul ▸ a3_isUnit.mul smoothFactor_isUnit)

/-- All six differences of the four `x`-coordinates are units: the three-torsion
subscheme is étale over the base. -/
theorem xc_sub_isUnit {k j : Fin 4} (h : k ≠ j) : IsUnit (xc k - xc j) := by
  have hsymm : ∀ u v : CoordinateRing, IsUnit (u - v) → IsUnit (v - u) := by
    intro u v hu; simpa only [neg_sub] using! hu.neg
  have h01 : IsUnit (xc 1 - xc 0) := by
    rw [xc_zero, sub_zero]; exact c_isUnit
  have h02 : IsUnit (xc 2 - xc 0) := by
    rw [xc_zero, sub_zero]
    exact isUnit_of_mul_isUnit_left (xc_two_mul ▸ a3_isUnit)
  have h03 : IsUnit (xc 3 - xc 0) := by
    rw [xc_zero, sub_zero]
    exact isUnit_of_mul_isUnit_left (xc_three_mul ▸ a3_isUnit)
  have h12 : IsUnit (xc 2 - xc 1) :=
    isUnit_of_mul_isUnit_left (xc_two_sub_one_mul ▸ smoothFactor_isUnit)
  have h13 : IsUnit (xc 3 - xc 1) :=
    isUnit_of_mul_isUnit_left
      (xc_three_sub_one_mul ▸ c_isUnit.mul smoothFactor_isUnit)
  have h23 : IsUnit (xc 3 - xc 2) :=
    isUnit_of_mul_isUnit_left
      (xc_three_sub_two_mul ▸ a3_isUnit.mul smoothFactor_isUnit)
  fin_cases k <;> fin_cases j <;>
    first
      | exact absurd rfl h
      | exact h01 | exact h02 | exact h03 | exact h12 | exact h13 | exact h23
      | exact hsymm _ _ h01 | exact hsymm _ _ h02 | exact hsymm _ _ h03
      | exact hsymm _ _ h12 | exact hsymm _ _ h13 | exact hsymm _ _ h23

/-! ## Complete factorization of the three-division polynomial -/

theorem psi_e1 : a1 ^ 2 + 3 * (xc 1 + xc 2 + xc 3) = 0 := by
  rw [a1_formula]; simp only [xc]
  linear_combination (1 : CoordinateRing) * tParam_relation

theorem psi_e2 : xc 1 * xc 2 + xc 1 * xc 3 + xc 2 * xc 3 = a1 * a3 := by
  rw [a1_formula, a3_ct]; simp only [xc]
  linear_combination (-(c * tParam) - 4 * c ^ 2) * tParam_relation

theorem psi_e3 : xc 1 * xc 2 * xc 3 = -a3 ^ 2 := by
  rw [a3_ct]; simp only [xc]
  linear_combination (-(c ^ 2 * tParam) - 2 * c ^ 3 + 3 * c ^ 4)
    * tParam_relation

/-- The three-division polynomial of the universal family splits completely
into the four `x`-coordinates of the universal sections. -/
theorem psiThree_factor (X : CoordinateRing) :
    universalCurve.Ψ₃.eval X
      = 3 * (X - xc 0) * (X - xc 1) * (X - xc 2) * (X - xc 3) := by
  have hb : universalCurve.Ψ₃.eval X
      = 3 * X ^ 4 + a1 ^ 2 * X ^ 3 + 3 * (a1 * a3) * X ^ 2
        + 3 * a3 ^ 2 * X := by
    simp only [WeierstrassCurve.Ψ₃, universalCurve, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat]
    ring
  rw [hb, xc_zero]
  linear_combination (X ^ 3) * psi_e1 - (3 * X ^ 2) * psi_e2
    + (3 * X) * psi_e3

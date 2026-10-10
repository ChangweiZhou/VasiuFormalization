import RequestProject.Vasiu.StandardModularLevelThreeNormalCoordinates

/-!
# Inverse coordinates for the nondegenerate level-three normal form

For `y² + axy + by = x³` with `Q = (d,d)` and `d` invertible, the curve
equation and the three-division equation are equivalent to

* `b = d(d-a-1)`;
* `F(a,d) = a² - 3ad + 3a + 3d² - 3d + 3 = 0`.

The apparent extra denominator in reversing the existing `B,C` presentation
is harmless on the elliptic locus: modulo these equations,

`a³ - 27b = 3(d+1)²(2a-3d+3)`.

Thus `3` and `d+1` are units whenever `a³-27b` is a unit.  The inverse is

`u = (a+3)/(3(d+1)), C = u²d, B = (u-1)C`.

All divisions below use specified units in an arbitrary commutative ring.
The construction proves the exact coordinate image and uniqueness of this
inverse; it does not assert the unproved geometric moduli interpretation of
the family or that arbitrary level structures admit this normal form.
-/

noncomputable section

namespace VasiuICM
namespace StandardModularLevelThreeNormalInverse

variable {A : Type*} [CommRing A]

/-- The remaining level-three relation after eliminating `b` by the equation
of the normalized second point. -/
def normalRelation (a d : A) : A :=
  a ^ 2 - 3 * a * d + 3 * a + 3 * d ^ 2 - 3 * d + 3

/-- Cancellation of `d` and `d³` requires units, not just nonzero elements. -/
theorem relations_of_equation_and_psi (a b d : A) (hd : IsUnit d)
    (heq : d ^ 2 + a * d ^ 2 + b * d = d ^ 3)
    (hpsi : 3 * d ^ 4 + a ^ 2 * d ^ 3 + 3 * a * b * d ^ 2 +
      3 * b ^ 2 * d = 0) :
    b = d * (d - a - 1) ∧ normalRelation a d = 0 := by
  have hb : b = d * (d - a - 1) := by
    apply hd.mul_left_cancel
    linear_combination heq
  refine ⟨hb, ?_⟩
  apply (hd.pow 3).mul_left_cancel
  rw [hb] at hpsi
  dsimp [normalRelation]
  linear_combination hpsi

/-- Conversely, the two reduced relations imply both original equations. -/
theorem equation_and_psi_of_relations (a b d : A)
    (hb : b = d * (d - a - 1)) (hf : normalRelation a d = 0) :
    d ^ 2 + a * d ^ 2 + b * d = d ^ 3 ∧
      3 * d ^ 4 + a ^ 2 * d ^ 3 + 3 * a * b * d ^ 2 +
        3 * b ^ 2 * d = 0 := by
  rw [hb]
  constructor
  · ring
  · dsimp [normalRelation] at hf
    linear_combination d ^ 3 * hf

/-- The precise algebraic nondegenerate normalized locus used here.
For the displayed curve the discriminant is `b³(a³-27b)`, so ellipticity
implies the last two unit conditions. -/
structure Parameters (A : Type*) [CommRing A] where
  a : A
  b : A
  d : A
  b_formula : b = d * (d - a - 1)
  level_relation : normalRelation a d = 0
  d_isUnit : IsUnit d
  b_isUnit : IsUnit b
  smooth_isUnit : IsUnit (a ^ 3 - 27 * b)

namespace Parameters

variable (p : Parameters A)

theorem smooth_factorization :
    p.a ^ 3 - 27 * p.b =
      3 * (p.d + 1) ^ 2 * (2 * p.a - 3 * p.d + 3) := by
  rw [p.b_formula]
  have hf := p.level_relation
  dsimp [normalRelation] at hf
  linear_combination (p.a + 3 * p.d - 3) * hf

include p in
theorem three_isUnit : IsUnit (3 : A) := by
  have h := p.smooth_isUnit
  rw [p.smooth_factorization] at h
  exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left h)

theorem dAddOne_isUnit : IsUnit (p.d + 1) := by
  have h := p.smooth_isUnit
  rw [p.smooth_factorization] at h
  have hs := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left h)
  rw [pow_two] at hs
  exact isUnit_of_mul_isUnit_left hs

theorem numerator_product :
    (p.a + 3) * (3 * p.d - p.a) = 3 * (p.d + 1) ^ 2 := by
  have hf := p.level_relation
  dsimp [normalRelation] at hf
  linear_combination -hf

theorem aAddThree_isUnit : IsUnit (p.a + 3) := by
  have h : IsUnit ((p.a + 3) * (3 * p.d - p.a)) := by
    rw [p.numerator_product]
    exact p.three_isUnit.mul (p.dAddOne_isUnit.pow 2)
  exact isUnit_of_mul_isUnit_left h

theorem scaleDenominator_isUnit : IsUnit (3 * (p.d + 1)) :=
  p.three_isUnit.mul p.dAddOne_isUnit

/-- The inverse scaling unit `(a+3)/(3(d+1))`. -/
def scalingUnit : Aˣ :=
  p.aAddThree_isUnit.unit * p.scaleDenominator_isUnit.unit⁻¹

theorem scalingUnit_mul_denominator :
    (p.scalingUnit : A) * (3 * (p.d + 1)) = p.a + 3 := by
  change (p.aAddThree_isUnit.unit : A) *
      (↑(p.scaleDenominator_isUnit.unit⁻¹) : A) * (3 * (p.d + 1)) = _
  have hi : (↑(p.scaleDenominator_isUnit.unit⁻¹) : A) * (3 * (p.d + 1)) = 1 :=
    Units.inv_mul_of_eq p.scaleDenominator_isUnit.unit_spec
  rw [mul_assoc, hi, mul_one]
  exact p.aAddThree_isUnit.unit_spec

theorem scalingUnit_quadratic :
    3 * (p.scalingUnit : A) ^ 2 - 3 * (p.scalingUnit : A) + 1 = 0 := by
  have ha : p.a = (p.scalingUnit : A) * (3 * (p.d + 1)) - 3 := by
    linear_combination -p.scalingUnit_mul_denominator
  have hf := p.level_relation
  dsimp [normalRelation] at hf
  rw [ha] at hf
  apply (p.three_isUnit.mul (p.dAddOne_isUnit.pow 2)).mul_left_cancel
  linear_combination hf

/-- The recovered original `C` coordinate. -/
def originalC : A := (p.scalingUnit : A) ^ 2 * p.d

/-- The recovered original `B` coordinate. -/
def originalB : A := ((p.scalingUnit : A) - 1) * p.originalC

theorem scalingUnit_mul_originalC :
    (p.scalingUnit : A) * p.originalC = p.originalB + p.originalC := by
  dsimp [originalB]
  ring

theorem original_level_relation :
    p.originalB ^ 3 = (p.originalB + p.originalC) ^ 3 := by
  dsimp [originalB, originalC]
  linear_combination
    -(p.scalingUnit : A) ^ 6 * p.d ^ 3 * p.scalingUnit_quadratic

theorem original_a1 :
    3 * p.originalC - 1 = p.a * (p.scalingUnit : A) := by
  dsimp [originalC]
  linear_combination
    (p.scalingUnit : A) * p.scalingUnit_mul_denominator - p.scalingUnit_quadratic

theorem original_a3 :
    -3 * p.originalC ^ 2 - p.originalB - 3 * p.originalB * p.originalC =
      p.b * (p.scalingUnit : A) ^ 3 := by
  have ha := p.original_a1
  dsimp [originalC] at ha
  rw [p.b_formula]
  dsimp [originalB, originalC]
  linear_combination
    -p.d * (p.scalingUnit : A) ^ 2 * ha -
      p.d ^ 2 * (p.scalingUnit : A) ^ 3 * p.scalingUnit_quadratic

theorem original_smooth_factor :
    (3 * p.originalC - 1) ^ 3 -
        27 * (-3 * p.originalC ^ 2 - p.originalB -
          3 * p.originalB * p.originalC) =
      (p.a ^ 3 - 27 * p.b) * (p.scalingUnit : A) ^ 3 := by
  rw [p.original_a1, p.original_a3]
  ring

theorem originalC_isUnit : IsUnit p.originalC :=
  (p.scalingUnit.isUnit.pow 2).mul p.d_isUnit

theorem originalBAddC_isUnit : IsUnit (p.originalB + p.originalC) := by
  rw [← p.scalingUnit_mul_originalC]
  exact p.scalingUnit.isUnit.mul p.originalC_isUnit

theorem original_a3_isUnit :
    IsUnit (-3 * p.originalC ^ 2 - p.originalB -
      3 * p.originalB * p.originalC) := by
  rw [p.original_a3]
  exact p.b_isUnit.mul (p.scalingUnit.isUnit.pow 3)

theorem original_smoothFactor_isUnit :
    IsUnit ((3 * p.originalC - 1) ^ 3 -
      27 * (-3 * p.originalC ^ 2 - p.originalB -
        3 * p.originalB * p.originalC)) := by
  rw [p.original_smooth_factor]
  exact p.smooth_isUnit.mul (p.scalingUnit.isUnit.pow 3)

theorem original_denominator_isUnit :
    IsUnit (p.originalC *
      (-3 * p.originalC ^ 2 - p.originalB - 3 * p.originalB * p.originalC) *
      ((3 * p.originalC - 1) ^ 3 -
        27 * (-3 * p.originalC ^ 2 - p.originalB -
          3 * p.originalB * p.originalC))) :=
  (p.originalC_isUnit.mul p.original_a3_isUnit).mul p.original_smoothFactor_isUnit

theorem normalize_originalC :
    (↑(p.scalingUnit⁻¹) : A) ^ 2 * p.originalC = p.d := by
  calc
    _ = ((↑(p.scalingUnit⁻¹) : A) * (p.scalingUnit : A)) ^ 2 * p.d := by
      dsimp [originalC]
      ring
    _ = p.d := by simp

theorem normalize_original_y :
    (↑(p.scalingUnit⁻¹) : A) ^ 3 * (p.originalB + p.originalC) = p.d := by
  rw [← p.scalingUnit_mul_originalC]
  calc
    _ = ((↑(p.scalingUnit⁻¹) : A) * (p.scalingUnit : A)) *
        ((↑(p.scalingUnit⁻¹) : A) ^ 2 * p.originalC) := by ring
    _ = p.d := by rw [Units.inv_mul, one_mul, p.normalize_originalC]

theorem normalize_original_a1 :
    (↑(p.scalingUnit⁻¹) : A) * (3 * p.originalC - 1) = p.a := by
  rw [p.original_a1]
  calc
    _ = p.a * ((↑(p.scalingUnit⁻¹) : A) * (p.scalingUnit : A)) := by ring
    _ = p.a := by simp

theorem normalize_original_a3 :
    (↑(p.scalingUnit⁻¹) : A) ^ 3 *
      (-3 * p.originalC ^ 2 - p.originalB - 3 * p.originalB * p.originalC) =
        p.b := by
  rw [p.original_a3]
  calc
    _ = p.b * ((↑(p.scalingUnit⁻¹) : A) * (p.scalingUnit : A)) ^ 3 := by ring
    _ = p.b := by simp

end Parameters

/-- The quadratic equation for the scaling unit follows from the original
cubic relation by cancelling the unit `C³`. -/
theorem original_scaling_quadratic (B C : A) (hC : IsUnit C) (u : Aˣ)
    (hu : (u : A) * C = B + C) (hlevel : B ^ 3 = (B + C) ^ 3) :
    3 * (u : A) ^ 2 - 3 * (u : A) + 1 = 0 := by
  have hB : B = ((u : A) - 1) * C := by linear_combination -hu
  rw [hB] at hlevel
  apply (hC.pow 3).mul_left_cancel
  linear_combination -hlevel

/-- Any original presentation giving the specified normal parameters has
exactly the displayed inverse coordinates.  No further choice of cover or
root is present on the nondegenerate locus. -/
theorem inverse_unique (p : Parameters A) (B C : A) (hC : IsUnit C) (u : Aˣ)
    (hu : (u : A) * C = B + C) (hlevel : B ^ 3 = (B + C) ^ 3)
    (hd : C = (u : A) ^ 2 * p.d) (ha : 3 * C - 1 = p.a * (u : A)) :
    p.scalingUnit = u ∧ p.originalC = C ∧ p.originalB = B := by
  have hquad := original_scaling_quadratic B C hC u hu hlevel
  have hlin : (u : A) * (3 * (p.d + 1)) = p.a + 3 := by
    apply u.isUnit.mul_left_cancel
    rw [hd] at ha
    linear_combination ha + hquad
  have hus : p.scalingUnit = u := by
    apply Units.ext
    apply p.scaleDenominator_isUnit.mul_left_cancel
    linear_combination p.scalingUnit_mul_denominator - hlin
  have hcs : p.originalC = C := by
    rw [Parameters.originalC, hus]
    exact hd.symm
  refine ⟨hus, hcs, ?_⟩
  rw [Parameters.originalB, hus, hcs]
  linear_combination hu

end StandardModularLevelThreeNormalInverse
end VasiuICM

#print axioms VasiuICM.StandardModularLevelThreeNormalInverse.Parameters.original_level_relation
#print axioms VasiuICM.StandardModularLevelThreeNormalInverse.Parameters.original_denominator_isUnit
#print axioms VasiuICM.StandardModularLevelThreeNormalInverse.inverse_unique

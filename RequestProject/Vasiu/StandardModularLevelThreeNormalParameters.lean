import RequestProject.Vasiu.StandardModularLevelThreeNormalInverse
import RequestProject.Vasiu.StandardModularLevelThreeNormalBaseChange

/-! # The normalized parameters of the actual universal curve

The existing family supplies the exact reduced normal-form equations and
all nondegeneracy conditions used by the inverse coordinate construction.
-/

noncomputable section

namespace VasiuICM.StandardModularIntegralLevelThree

open StandardModularLevelThreeNormalInverse

variable (R : Type) [CommRing R]

theorem normalCurve_psiThree :
    3 * normalSecondCoord R ^ 4 + (normalCurve R).a₁ ^ 2 * normalSecondCoord R ^ 3 +
      3 * (normalCurve R).a₁ * (normalCurve R).a₃ * normalSecondCoord R ^ 2 +
      3 * (normalCurve R).a₃ ^ 2 * normalSecondCoord R = 0 := by
  have h := secondLevelPoint_psiThree R
  simp only [WeierstrassCurve.Ψ₃, universalCurve, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat, zero_mul,
    add_zero, mul_zero, zero_add] at h
  rw [a1Coord_formula] at h
  simp only [normalCurve_a₁, normalCurve_a₃, normalSecondCoord]
  linear_combination (↑((normalizingUnit R)⁻¹) : CoordinateRing R) ^ 8 * h

theorem normalCurve_reduced_relations :
    (normalCurve R).a₃ = normalSecondCoord R *
      (normalSecondCoord R - (normalCurve R).a₁ - 1) ∧
    normalRelation (normalCurve R).a₁ (normalSecondCoord R) = 0 := by
  apply relations_of_equation_and_psi _ _ _ (normalSecondCoord_isUnit R)
  · have h := secondLevelPoint_onNormalCurve R
    rw [WeierstrassCurve.Affine.equation_iff] at h
    simp only [normalCurve_a₂, normalCurve_a₄, normalCurve_a₆,
      zero_mul, add_zero] at h
    linear_combination h
  · exact normalCurve_psiThree R

theorem normalCurve_a3_isUnit : IsUnit (normalCurve R).a₃ := by
  rw [normalCurve_a₃]
  exact (((normalizingUnit R)⁻¹).isUnit.pow 3).mul (a3Coord_isUnit R)

theorem normalCurve_smoothFactor_isUnit :
    IsUnit ((normalCurve R).a₁ ^ 3 - 27 * (normalCurve R).a₃) := by
  have h : (normalCurve R).a₁ ^ 3 - 27 * (normalCurve R).a₃ =
      (↑((normalizingUnit R)⁻¹) : CoordinateRing R) ^ 3 *
        (a1Coord R ^ 3 - 27 * a3Coord R) := by
    rw [normalCurve_a₁, normalCurve_a₃, a1Coord_formula]
    ring
  rw [h]
  exact (((normalizingUnit R)⁻¹).isUnit.pow 3).mul (smoothFactor_isUnit R)

/-- Actual normalized parameters, with every defining equation proved. -/
def normalParameters : Parameters (CoordinateRing R) where
  a := (normalCurve R).a₁
  b := (normalCurve R).a₃
  d := normalSecondCoord R
  b_formula := (normalCurve_reduced_relations R).1
  level_relation := (normalCurve_reduced_relations R).2
  d_isUnit := normalSecondCoord_isUnit R
  b_isUnit := normalCurve_a3_isUnit R
  smooth_isUnit := normalCurve_smoothFactor_isUnit R

/-- Reversing normalization recovers the literal original coefficients. -/
theorem normalParameters_inverse :
    (normalParameters R).scalingUnit = normalizingUnit R ∧
      (normalParameters R).originalC = cCoord R ∧
      (normalParameters R).originalB = bCoord R := by
  apply inverse_unique (normalParameters R) (bCoord R) (cCoord R)
    (cCoord_isUnit R) (normalizingUnit R) (normalizingUnit_mul_c R) (coord_relation R)
  · change cCoord R = (normalizingUnit R : CoordinateRing R) ^ 2 * normalSecondCoord R
    simp only [normalSecondCoord]
    calc
      _ = ((normalizingUnit R : CoordinateRing R) *
        (↑((normalizingUnit R)⁻¹) : CoordinateRing R)) ^ 2 * cCoord R := by simp
      _ = _ := by ring
  · change 3 * cCoord R - 1 = (normalCurve R).a₁ * (normalizingUnit R : CoordinateRing R)
    rw [normalCurve_a₁]
    calc
      _ = ((↑((normalizingUnit R)⁻¹) : CoordinateRing R) *
        (normalizingUnit R : CoordinateRing R)) * (3 * cCoord R - 1) := by simp
      _ = _ := by ring

end VasiuICM.StandardModularIntegralLevelThree

#print axioms VasiuICM.StandardModularIntegralLevelThree.normalParameters_inverse

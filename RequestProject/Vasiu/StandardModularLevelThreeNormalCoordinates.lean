import RequestProject.Vasiu.StandardModularIntegralUniversalCurve

/-!
# Normal coordinates on the integral level-three family

The actual universal sections are `P = (0,0)` and `Q = (C,B+C)`.
The relation `B³ = (B+C)³`, together with the invertibility of `C`, implies
`C² = -3B(B+C)`, so `B+C` is invertible as well.  Consequently the admissible
change of variables with `u = (B+C)/C` and `r = s = t = 0` sends their inverse
coordinates to `(0,0)` and `(d,d)`.  All quotients here are expressed using
units; no field assumption is made.

These are concrete coordinate identities for the existing family.  They do
not assert representability of a moduli problem or a canonical-model comparison.
-/

noncomputable section

namespace VasiuICM
namespace StandardModularIntegralLevelThree

variable (R : Type) [CommRing R]

/-- The denominator already inverted in the coordinate ring contains `C`. -/
theorem cCoord_isUnit : IsUnit (cCoord R) := by
  have h := denominator_isUnit R
  simp only [denominatorBase, map_mul] at h
  exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left h)

/-- Cancel the unit `C` in the defining cubic relation. -/
theorem cCoord_sq :
    cCoord R ^ 2 = -3 * bCoord R * (bCoord R + cCoord R) := by
  apply (cCoord_isUnit R).mul_left_cancel
  linear_combination -(coord_relation R)

/-- The second section's original `y`-coordinate is a unit. -/
theorem bAddCCoord_isUnit : IsUnit (bCoord R + cCoord R) := by
  have h : IsUnit (-3 * bCoord R * (bCoord R + cCoord R)) := by
    rw [← cCoord_sq R]
    exact (cCoord_isUnit R).pow 2
  exact isUnit_of_mul_isUnit_right h

/-- The scaling unit `(B+C)/C`. -/
def normalizingUnit : (CoordinateRing R)ˣ :=
  (bAddCCoord_isUnit R).unit * (cCoord_isUnit R).unit⁻¹

theorem normalizingUnit_mul_c :
    (normalizingUnit R : CoordinateRing R) * cCoord R = bCoord R + cCoord R := by
  change ((bAddCCoord_isUnit R).unit : CoordinateRing R) *
      (↑((cCoord_isUnit R).unit⁻¹) : CoordinateRing R) * cCoord R = _
  have hc : (↑((cCoord_isUnit R).unit⁻¹) : CoordinateRing R) * cCoord R = 1 :=
    Units.inv_mul_of_eq (cCoord_isUnit R).unit_spec
  rw [mul_assoc, hc, mul_one]
  exact (bAddCCoord_isUnit R).unit_spec

/-- The admissible variable change used to normalize the actual sections. -/
def normalizingChange : WeierstrassCurve.VariableChange (CoordinateRing R) :=
  ⟨normalizingUnit R, 0, 0, 0⟩

/-- The common coordinate of the normalized second section. -/
def normalSecondCoord : CoordinateRing R :=
  (↑((normalizingUnit R)⁻¹) : CoordinateRing R) ^ 2 * cCoord R

theorem normalSecondCoord_isUnit : IsUnit (normalSecondCoord R) :=
  (((normalizingUnit R)⁻¹).isUnit.pow 2).mul (cCoord_isUnit R)

theorem normalSecondCoord_eq_scaled_y :
    normalSecondCoord R =
      (↑((normalizingUnit R)⁻¹) : CoordinateRing R) ^ 3 * (bCoord R + cCoord R) := by
  symm
  rw [← normalizingUnit_mul_c R]
  calc
    (↑((normalizingUnit R)⁻¹) : CoordinateRing R) ^ 3 *
        ((normalizingUnit R : CoordinateRing R) * cCoord R) =
      (↑((normalizingUnit R)⁻¹) : CoordinateRing R) ^ 2 *
        ((↑((normalizingUnit R)⁻¹) : CoordinateRing R) *
          (normalizingUnit R : CoordinateRing R)) * cCoord R := by ring
    _ = normalSecondCoord R := by rw [Units.inv_mul, mul_one]; rfl

/-- The first section is fixed by the inverse coordinate formulas. -/
theorem firstLevelPoint_normalCoordinates :
    (↑((normalizingChange R).u⁻¹) : CoordinateRing R) ^ 2 *
        (0 - (normalizingChange R).r) = 0 ∧
      (↑((normalizingChange R).u⁻¹) : CoordinateRing R) ^ 3 *
        (0 - (normalizingChange R).s * (0 - (normalizingChange R).r) -
          (normalizingChange R).t) = 0 := by
  simp [normalizingChange]

/-- The second section has equal inverse coordinates, exactly as required by
the level-three normal form. -/
theorem secondLevelPoint_normalCoordinates :
    (↑((normalizingChange R).u⁻¹) : CoordinateRing R) ^ 2 *
        (cCoord R - (normalizingChange R).r) = normalSecondCoord R ∧
      (↑((normalizingChange R).u⁻¹) : CoordinateRing R) ^ 3 *
        ((bCoord R + cCoord R) -
          (normalizingChange R).s * (cCoord R - (normalizingChange R).r) -
          (normalizingChange R).t) = normalSecondCoord R := by
  constructor
  · simp [normalizingChange, normalSecondCoord]
  · simpa only [normalizingChange, sub_zero, zero_mul] using!
      (normalSecondCoord_eq_scaled_y R).symm

/-- The actual universal curve after the admissible change of variables. -/
def normalCurve : WeierstrassCurve (CoordinateRing R) :=
  normalizingChange R • universalCurve R

theorem normalCurve_a₁ :
    (normalCurve R).a₁ =
      (↑((normalizingUnit R)⁻¹) : CoordinateRing R) * (3 * cCoord R - 1) := by
  simp [normalCurve, WeierstrassCurve.variableChange_a₁, normalizingChange,
    universalCurve, a1Coord_formula]

@[simp] theorem normalCurve_a₂ : (normalCurve R).a₂ = 0 := by
  simp [normalCurve, WeierstrassCurve.variableChange_a₂, normalizingChange, universalCurve]

theorem normalCurve_a₃ :
    (normalCurve R).a₃ =
      (↑((normalizingUnit R)⁻¹) : CoordinateRing R) ^ 3 * a3Coord R := by
  simp [normalCurve, WeierstrassCurve.variableChange_a₃, normalizingChange, universalCurve]

@[simp] theorem normalCurve_a₄ : (normalCurve R).a₄ = 0 := by
  simp [normalCurve, WeierstrassCurve.variableChange_a₄, normalizingChange, universalCurve]

@[simp] theorem normalCurve_a₆ : (normalCurve R).a₆ = 0 := by
  simp [normalCurve, WeierstrassCurve.variableChange_a₆, normalizingChange, universalCurve]

/-- The normalized family remains elliptic. -/
theorem normalCurve_isElliptic : (normalCurve R).IsElliptic := by
  letI := universalCurve_isElliptic R
  change (normalizingChange R • universalCurve R).IsElliptic
  infer_instance

/-- Scaling the coordinates as above preserves the actual Weierstrass equation. -/
theorem normalCurve_equation (x y : CoordinateRing R)
    (h : (universalCurve R).toAffine.Equation x y) :
    (normalCurve R).toAffine.Equation
      ((↑((normalizingUnit R)⁻¹) : CoordinateRing R) ^ 2 * x)
      ((↑((normalizingUnit R)⁻¹) : CoordinateRing R) ^ 3 * y) := by
  rw [WeierstrassCurve.Affine.equation_iff] at h ⊢
  simp only [universalCurve, zero_mul, add_zero] at h
  rw [a1Coord_formula] at h
  simp only [normalCurve_a₁, normalCurve_a₂, normalCurve_a₃, normalCurve_a₄,
    normalCurve_a₆, zero_mul, add_zero]
  linear_combination (↑((normalizingUnit R)⁻¹) : CoordinateRing R) ^ 6 * h

theorem firstLevelPoint_onNormalCurve : (normalCurve R).toAffine.Equation 0 0 := by
  rw [WeierstrassCurve.Affine.equation_zero, normalCurve_a₆]

theorem secondLevelPoint_onNormalCurve :
    (normalCurve R).toAffine.Equation (normalSecondCoord R) (normalSecondCoord R) := by
  have h := normalCurve_equation R (cCoord R) (bCoord R + cCoord R)
    (secondLevelPoint_onCurve R)
  change (normalCurve R).toAffine.Equation (normalSecondCoord R) _ at h
  rw [← normalSecondCoord_eq_scaled_y R] at h
  exact h

end StandardModularIntegralLevelThree
end VasiuICM

#print axioms VasiuICM.StandardModularIntegralLevelThree.secondLevelPoint_normalCoordinates
#print axioms VasiuICM.StandardModularIntegralLevelThree.secondLevelPoint_onNormalCurve

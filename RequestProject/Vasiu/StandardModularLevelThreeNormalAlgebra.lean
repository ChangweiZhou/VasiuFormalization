import RequestProject.Vasiu.StandardModularLevelThreeNormalParameterMap
import Mathlib.RingTheory.MvPolynomial.Localization

/-!
# An independent normalized level-three coordinate algebra

This presentation is defined directly from the reduced equation in the two
indeterminates `A,D`. Its denominator is
`D * (D * (D-A-1)) * (A^3 - 27 * (D * (D-A-1)))`.
The defining relation and all unit conditions of its universal parameters
follow from this quotient and localization, without a representability
assumption or a comparison with the original `B,C` coordinate algebra.
-/

noncomputable section

attribute [local instance] MvPolynomial.algebraMvPolynomial

namespace VasiuICM.StandardModularIntegralLevelThree

open StandardModularLevelThreeNormalInverse

variable (R : Type) [CommRing R]

/-- The independent polynomial ring in the normalized coordinates `A,D`. -/
abbrev NormalPolynomialRing : Type := MvPolynomial (Fin 2) R

def normalAPolynomial : NormalPolynomialRing R := MvPolynomial.X 0

def normalDPolynomial : NormalPolynomialRing R := MvPolynomial.X 1

/-- `A² - 3AD + 3A + 3D² - 3D + 3`. -/
def normalLevelRelation : NormalPolynomialRing R :=
  normalRelation (normalAPolynomial R) (normalDPolynomial R)

def normalLevelIdeal : Ideal (NormalPolynomialRing R) :=
  Ideal.span {normalLevelRelation R}

/-- The independent quotient `R[A,D]/(F)`. -/
abbrev NormalAffineRing : Type := NormalPolynomialRing R ⧸ normalLevelIdeal R

def normalABase : NormalAffineRing R :=
  Ideal.Quotient.mk (normalLevelIdeal R) (normalAPolynomial R)

def normalDBase : NormalAffineRing R :=
  Ideal.Quotient.mk (normalLevelIdeal R) (normalDPolynomial R)

def normalBBase : NormalAffineRing R :=
  normalDBase R * (normalDBase R - normalABase R - 1)

def normalSmoothFactorBase : NormalAffineRing R :=
  normalABase R ^ 3 - 27 * normalBBase R

def normalDenominatorBase : NormalAffineRing R :=
  normalDBase R * normalBBase R * normalSmoothFactorBase R

/-- The direct normalized presentation with precisely its three unit conditions. -/
abbrev NormalCoordinateRing : Type := Localization.Away (normalDenominatorBase R)

def normalACoord : NormalCoordinateRing R :=
  algebraMap (NormalAffineRing R) (NormalCoordinateRing R) (normalABase R)

def normalDCoord : NormalCoordinateRing R :=
  algebraMap (NormalAffineRing R) (NormalCoordinateRing R) (normalDBase R)

def normalBCoord : NormalCoordinateRing R :=
  algebraMap (NormalAffineRing R) (NormalCoordinateRing R) (normalBBase R)

theorem normalLevelRelation_mk_zero :
    Ideal.Quotient.mk (normalLevelIdeal R) (normalLevelRelation R) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)

theorem normalBase_relation : normalRelation (normalABase R) (normalDBase R) = 0 := by
  have h := normalLevelRelation_mk_zero R
  simpa only [normalLevelRelation, normalRelation, normalABase, normalDBase,
    map_add, map_sub, map_mul, map_pow, map_ofNat] using h

theorem normalCoord_relation : normalRelation (normalACoord R) (normalDCoord R) = 0 := by
  have h := congrArg (algebraMap (NormalAffineRing R) (NormalCoordinateRing R))
    (normalBase_relation R)
  simpa only [normalRelation, normalACoord, normalDCoord,
    map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero] using h

theorem normalBCoord_formula :
    normalBCoord R = normalDCoord R * (normalDCoord R - normalACoord R - 1) := by
  simp only [normalBCoord, normalBBase, normalDCoord, normalACoord,
    map_mul, map_sub, map_one]

theorem normalDenominator_isUnit :
    IsUnit (algebraMap (NormalAffineRing R) (NormalCoordinateRing R)
      (normalDenominatorBase R)) :=
  IsLocalization.Away.algebraMap_isUnit _

theorem normalDCoord_isUnit : IsUnit (normalDCoord R) := by
  have h := normalDenominator_isUnit R
  simp only [normalDenominatorBase, map_mul] at h
  exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left h)

theorem normalBCoord_isUnit : IsUnit (normalBCoord R) := by
  have h := normalDenominator_isUnit R
  simp only [normalDenominatorBase, map_mul] at h
  exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left h)

theorem normalSmoothFactor_isUnit :
    IsUnit (normalACoord R ^ 3 - 27 * normalBCoord R) := by
  have h := normalDenominator_isUnit R
  simp only [normalDenominatorBase, map_mul] at h
  have hs := isUnit_of_mul_isUnit_right h
  simpa only [normalSmoothFactorBase, normalACoord, normalBCoord,
    map_sub, map_pow, map_mul, map_ofNat] using hs

/-- Universal parameters obtained directly from the independent presentation. -/
def normalUniversalParameters : Parameters (NormalCoordinateRing R) where
  a := normalACoord R
  b := normalBCoord R
  d := normalDCoord R
  b_formula := normalBCoord_formula R
  level_relation := normalCoord_relation R
  d_isUnit := normalDCoord_isUnit R
  b_isUnit := normalBCoord_isUnit R
  smooth_isUnit := normalSmoothFactor_isUnit R

/-- The marked normalized coordinate satisfies both required polynomial equations. -/
theorem normalUniversalParameters_equations :
    normalDCoord R ^ 2 + normalACoord R * normalDCoord R ^ 2 +
        normalBCoord R * normalDCoord R = normalDCoord R ^ 3 ∧
      3 * normalDCoord R ^ 4 + normalACoord R ^ 2 * normalDCoord R ^ 3 +
        3 * normalACoord R * normalBCoord R * normalDCoord R ^ 2 +
        3 * normalBCoord R ^ 2 * normalDCoord R = 0 :=
  equation_and_psi_of_relations _ _ _ (normalBCoord_formula R) (normalCoord_relation R)

end VasiuICM.StandardModularIntegralLevelThree

#print axioms VasiuICM.StandardModularIntegralLevelThree.normalUniversalParameters
#print axioms VasiuICM.StandardModularIntegralLevelThree.normalUniversalParameters_equations

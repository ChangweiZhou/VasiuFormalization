import RequestProject.Vasiu.OriginalLevelThreeCoefficientJacobianUnit
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! An explicit standard-etale polynomial pair over R[C].
This module constructs the pair only. Its equivalence with the original
CoordinateRing is a separate obligation; no replacement-ring claim is made. -/
noncomputable section
open Polynomial
namespace VasiuICM.StandardModularIntegralLevelThree

private def coefficientMonicQuadratic {A : Type*} [CommRing A] (c u : A) : A[X] :=
  X ^ 2 + (C c * X + C (u * c ^ 2))

private theorem coefficientMonicQuadratic_monic {A : Type*} [CommRing A] (c u : A) :
    (coefficientMonicQuadratic c u).Monic := by
  apply monic_X_pow_add
  exact degree_linear_lt

private theorem coefficientMonicQuadratic_bezout {A : Type*} [CommRing A]
    (c u : A) (hu : 3 * u = 1) :
    (coefficientMonicQuadratic c u).derivative *
        (-3 * (coefficientMonicQuadratic c u).derivative) +
      coefficientMonicQuadratic c u * 12 = C c ^ 2 := by
  have hu' : (3 : A[X]) * C u = 1 := by
    simpa only [map_mul, map_ofNat, map_one] using! congrArg (C : A →+* A[X]) hu
  simp only [coefficientMonicQuadratic, derivative_add, derivative_pow,
    derivative_X, derivative_mul, derivative_C, zero_mul, one_mul, mul_one, add_zero,
    zero_add, pow_one]
  simp only [map_mul, map_pow, map_ofNat, map_natCast]
  linear_combination 4 * C c ^ 2 * hu'

variable (R : Type) [CommRing R]

def coefficientInverseThree (h3 : IsUnit (3 : R)) : R := ↑(h3.unit⁻¹)

theorem coefficientInverseThree_spec (h3 : IsUnit (3 : R)) :
    3 * coefficientInverseThree R h3 = 1 := by
  change (3 : R) * ↑(h3.unit⁻¹) = 1
  simpa only [h3.unit_spec] using! Units.mul_inv h3.unit

def coefficientEtaleA3 : (Polynomial R)[X] :=
  -3 * C (X : Polynomial R) ^ 2 - X - 3 * X * C (X : Polynomial R)

def coefficientEtaleDenominatorTail : (Polynomial R)[X] :=
  coefficientEtaleA3 R * ((3 * C (X : Polynomial R) - 1) ^ 3 -
    27 * coefficientEtaleA3 R)

def originalCoefficientStandardEtalePair (h3 : IsUnit (3 : R)) :
    StandardEtalePair (Polynomial R) where
  f := coefficientMonicQuadratic (X : Polynomial R) (C (coefficientInverseThree R h3))
  monic_f := coefficientMonicQuadratic_monic _ _
  g := C (X : Polynomial R) * coefficientEtaleDenominatorTail R
  cond := by
    let f := coefficientMonicQuadratic (X : Polynomial R)
      (C (coefficientInverseThree R h3))
    let h := coefficientEtaleDenominatorTail R
    refine ⟨-3 * f.derivative * h ^ 2, 12 * h ^ 2, 2, ?_⟩
    have hu : (3 : Polynomial R) * C (coefficientInverseThree R h3) = 1 := by
      simpa only [map_mul, map_ofNat, map_one] using!
        congrArg (C : R →+* Polynomial R) (coefficientInverseThree_spec R h3)
    have hb := coefficientMonicQuadratic_bezout (X : Polynomial R)
      (C (coefficientInverseThree R h3)) hu
    change f.derivative * (-3 * f.derivative * h ^ 2) + f * (12 * h ^ 2) =
      (C (X : Polynomial R) * h) ^ 2
    change f.derivative * (-3 * f.derivative) + f * 12 = _ at hb
    linear_combination h ^ 2 * hb

end VasiuICM.StandardModularIntegralLevelThree
#print axioms VasiuICM.StandardModularIntegralLevelThree.originalCoefficientStandardEtalePair

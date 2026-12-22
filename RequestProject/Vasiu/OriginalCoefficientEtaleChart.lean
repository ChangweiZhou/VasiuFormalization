import RequestProject.Vasiu.OriginalCoefficientStandardEtalePair
import RequestProject.Vasiu.OriginalCoefficientPointHom

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual two-sided algebra isomorphism from the original coefficient ring
onto its explicit standard-etale presentation over R[C]. -/
noncomputable section
open Polynomial
namespace VasiuICM.StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]

def coefficientParameterMap : Polynomial R →+* CoordinateRing R :=
  (Polynomial.aeval (cCoord R)).toRingHom

instance coefficientParameterAlgebra : Algebra (Polynomial R) (CoordinateRing R) :=
  (coefficientParameterMap R).toAlgebra

@[simp] theorem coefficientParameter_C (r : R) :
    algebraMap (Polynomial R) (CoordinateRing R) (C r) =
      algebraMap R (CoordinateRing R) r := by
  change Polynomial.aeval (cCoord R) (C r) = _
  simp

@[simp] theorem coefficientParameter_X :
    algebraMap (Polynomial R) (CoordinateRing R) X = cCoord R := by
  change Polynomial.aeval (cCoord R) X = _
  simp

private theorem coefficientEtale_hasMap (h3 : IsUnit (3 : R)) :
    (originalCoefficientStandardEtalePair R h3).HasMap (bCoord R) := by
  let u := algebraMap R (CoordinateRing R) (coefficientInverseThree R h3)
  have hu : (3 : CoordinateRing R) * u = 1 := by
    simpa only [map_mul,map_ofNat,map_one] using!
      congrArg (algebraMap R (CoordinateRing R)) (coefficientInverseThree_spec R h3)
  have hz : bCoord R ^ 2 + (cCoord R * bCoord R + u * cCoord R ^ 2) = 0 := by
    have hunit : IsUnit (-3 * cCoord R) := by
      simpa only [map_ofNat] using!
        ((h3.map (algebraMap R (CoordinateRing R))).neg).mul
          (coefficient_cCoord_isUnit R)
    apply hunit.mul_left_cancel
    rw [mul_zero]
    linear_combination coord_relation R - cCoord R ^ 3 * hu
  constructor
  · change Polynomial.aeval (bCoord R)
      (X ^ 2 + (C (X : Polynomial R) * X +
        C (C (coefficientInverseThree R h3) * (X : Polynomial R) ^ 2))) = 0
    simpa only [map_add,map_mul,map_pow,aeval_X,aeval_C,
      coefficientParameter_X,coefficientParameter_C] using hz
  · change IsUnit (Polynomial.aeval (bCoord R)
      (C (X : Polynomial R) * coefficientEtaleDenominatorTail R))
    simpa only [coefficientEtaleDenominatorTail,coefficientEtaleA3,map_mul,map_sub,
      map_pow,map_neg,map_ofNat,map_one,aeval_C,aeval_X,coefficientParameter_X,
      denominatorBase,smoothFactorBase,a1Base,a3Base,bCoord,cCoord,mul_assoc] using
        denominator_isUnit R

abbrev OriginalCoefficientEtaleRing (h3 : IsUnit (3 : R)) :=
  (originalCoefficientStandardEtalePair R h3).Ring

private def coefficientEtaleGround (h3 : IsUnit (3 : R)) :
    R →+* OriginalCoefficientEtaleRing R h3 :=
  (algebraMap (Polynomial R) (OriginalCoefficientEtaleRing R h3)).comp Polynomial.C

private def coefficientEtaleBack (h3 : IsUnit (3 : R)) :
    CoordinateRing R →+* OriginalCoefficientEtaleRing R h3 := by
  let P := originalCoefficientStandardEtalePair R h3
  let c : P.Ring := algebraMap (Polynomial R) P.Ring X
  have hf : P.X ^ 2 + (c * P.X +
      coefficientEtaleGround R h3 (coefficientInverseThree R h3) * c ^ 2) = 0 := by
    have h := P.hasMap_X.1
    change Polynomial.aeval P.X
      (X ^ 2 + (C (X : Polynomial R) * X +
        C (C (coefficientInverseThree R h3) * (X : Polynomial R) ^ 2))) = 0 at h
    simpa only [map_add,map_mul,map_pow,aeval_X,aeval_C] using! h
  have hu : (3 : P.Ring) *
      coefficientEtaleGround R h3 (coefficientInverseThree R h3) = 1 := by
    simpa only [map_mul,map_ofNat,map_one] using!
      congrArg (coefficientEtaleGround R h3) (coefficientInverseThree_spec R h3)
  have hr : P.X ^ 3 - (P.X + c) ^ 3 = 0 := by
    linear_combination -3 * c * hf + c ^ 3 * hu
  have hd : IsUnit (c * (-3*c^2-P.X-3*P.X*c) *
      ((3*c-1)^3-27*(-3*c^2-P.X-3*P.X*c))) := by
    have h := P.hasMap_X.2
    change IsUnit (Polynomial.aeval P.X
      (C (X : Polynomial R) * coefficientEtaleDenominatorTail R)) at h
    simpa only [coefficientEtaleDenominatorTail,coefficientEtaleA3,map_mul,map_sub,
      map_pow,map_neg,map_ofNat,map_one,aeval_X,aeval_C,mul_assoc] using h
  exact coefficientPointHom R (coefficientEtaleGround R h3) P.X c hr hd

@[simp] private theorem coefficientEtaleBack_b (h3 : IsUnit (3 : R)) :
    coefficientEtaleBack R h3 (bCoord R) =
      (originalCoefficientStandardEtalePair R h3).X := by
  simp only [coefficientEtaleBack, coefficientPointHom_b]

@[simp] private theorem coefficientEtaleBack_c (h3 : IsUnit (3 : R)) :
    coefficientEtaleBack R h3 (cCoord R) =
      algebraMap (Polynomial R) (OriginalCoefficientEtaleRing R h3) X := by
  simp only [coefficientEtaleBack, coefficientPointHom_c]

@[simp] private theorem coefficientEtaleBack_ground (h3 : IsUnit (3 : R)) (r : R) :
    coefficientEtaleBack R h3 (algebraMap R (CoordinateRing R) r) =
      coefficientEtaleGround R h3 r := by
  simp only [coefficientEtaleBack, coefficientPointHom_ground]

private def coefficientEtaleBackAlg (h3 : IsUnit (3 : R)) :
    CoordinateRing R →ₐ[Polynomial R] OriginalCoefficientEtaleRing R h3 where
  __ := coefficientEtaleBack R h3
  commutes' p := by
    have h : (coefficientEtaleBack R h3).comp
        (algebraMap (Polynomial R) (CoordinateRing R)) =
        algebraMap (Polynomial R) (OriginalCoefficientEtaleRing R h3) := by
      apply Polynomial.ringHom_ext
      · intro r
        simp only [RingHom.comp_apply,coefficientParameter_C,coefficientEtaleBack_ground]
        rfl
      · simp only [RingHom.comp_apply,coefficientParameter_X,coefficientEtaleBack_c]
    exact DFunLike.congr_fun h p

/-- The original ring itself, with C as polynomial parameter, is the genuine
standard-etale pair algebra; both inverse identities are proved. -/
def originalCoefficientEtaleChartEquiv (h3 : IsUnit (3 : R)) :
    OriginalCoefficientEtaleRing R h3 ≃ₐ[Polynomial R] CoordinateRing R := by
  let P := originalCoefficientStandardEtalePair R h3
  let f := P.lift (bCoord R) (coefficientEtale_hasMap R h3)
  let g := coefficientEtaleBackAlg R h3
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · apply AlgHom.coe_ringHom_injective
    apply coefficientPointHom_ext R
    · intro r
      change f (coefficientEtaleBack R h3 (algebraMap R (CoordinateRing R) r)) = _
      rw [coefficientEtaleBack_ground]
      change f (algebraMap (Polynomial R) P.Ring (C r)) = _
      rw [f.commutes,coefficientParameter_C]
      rfl
    · change f (coefficientEtaleBack R h3 (bCoord R)) = bCoord R
      rw [coefficientEtaleBack_b]
      exact P.lift_X _ _
    · change f (coefficientEtaleBack R h3 (cCoord R)) = cCoord R
      rw [coefficientEtaleBack_c,f.commutes,coefficientParameter_X]
  · apply P.hom_ext
    change g (f P.X) = P.X
    rw [P.lift_X]
    exact coefficientEtaleBack_b R h3

end VasiuICM.StandardModularIntegralLevelThree
#print axioms VasiuICM.StandardModularIntegralLevelThree.originalCoefficientEtaleChartEquiv

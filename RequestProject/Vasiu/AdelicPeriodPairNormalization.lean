import RequestProject.Vasiu.ResidualPeriodNormalizedQuotientRelation
import RequestProject.Vasiu.StandardModularFullLevelSaturation

/-! Canonical normalization of an arbitrary representative by the actual
rational/integral factorization used in adelicPeriodClassifyingMap. -/
noncomputable section
-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000
-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularFullLevelReduction
open StandardModularHodgePeriod

 def canonicalPeriodIntegralFactor (x : ComplexUniformizationPairs) :
    generalLinearTwoMatrixIntegralSubgroup :=
  ⟨rationalAdelicLatticeIntegralFactor
      (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ x.2),
    rationalAdelicLatticeIntegralFactor_integral _⟩

 def canonicalPeriodRationalFactor (x : ComplexUniformizationPairs) : RationalGL2 :=
  (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ).symm
    (rationalAdelicLatticeBasisChange
      (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ x.2))

 def canonicalPeriodNormalizedHodge (x : ComplexUniformizationPairs) : HodgeDomain :=
  rationalConjugateHodgePoint (canonicalPeriodRationalFactor x)⁻¹ x.1

 def canonicalPeriodNormalizedPair (x : ComplexUniformizationPairs) :
    ComplexUniformizationPairs :=
  normalizedIntegralPeriodPair (canonicalPeriodNormalizedHodge x)
    (canonicalPeriodIntegralFactor x)

 theorem canonicalPeriodNormalizedPair_rel (x : ComplexUniformizationPairs) :
    ComplexUniformizationRel (generalLinearTwoFiniteAdelePrincipalLevel 3)
      (canonicalPeriodNormalizedPair x) x := by
  let e := GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ
    (A := RationalFiniteAdeleRing)
  refine ⟨canonicalPeriodRationalFactor x, 1, ?_, ?_⟩
  · change x.1.val = rationalToRealGL2 (canonicalPeriodRationalFactor x) *
      (rationalToRealGL2 (canonicalPeriodRationalFactor x)⁻¹ * x.1.val *
        (rationalToRealGL2 (canonicalPeriodRationalFactor x)⁻¹)⁻¹) *
      (rationalToRealGL2 (canonicalPeriodRationalFactor x))⁻¹
    rw [map_inv]
    group
  · apply e.injective
    change e x.2 = e (rationalToFiniteAdeles (canonicalPeriodRationalFactor x) *
      e.symm (canonicalPeriodIntegralFactor x).val * 1)
    rw [mul_one, map_mul, e.apply_symm_apply, rationalToFiniteAdeles_matrix]
    simpa only [canonicalPeriodRationalFactor, canonicalPeriodIntegralFactor,
      MulEquiv.apply_symm_apply] using
      (rationalAdelicLatticeLeftFactor_factorization (e x.2)).symm

#print axioms canonicalPeriodNormalizedPair_rel
end VasiuICM.StandardModularPeriodUniformization

import RequestProject.Vasiu.AdelicPeriodPairNormalization
import RequestProject.Vasiu.StandardModularAdelicPeriodComparison

/-! Equality of the actual adelic classifiers implies the actual principal
level-three double-coset relation. No supplied comparison equivalence. -/
noncomputable section
-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000
-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularFullLevelReduction

 theorem adelicPeriodClassifyingMap_canonical_normalization (x : ComplexUniformizationPairs) :
    adelicPeriodClassifyingMap x.1
      (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ x.2) =
      residualPeriodClassifyingMap (canonicalPeriodNormalizedHodge x)
        (integralMatrixModThree (canonicalPeriodIntegralFactor x)) := rfl

 theorem complexUniformizationRel_of_adelicPeriodClassifyingMap_eq
    (x y : ComplexUniformizationPairs)
    (he : adelicPeriodClassifyingMap x.1
        (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ x.2) =
      adelicPeriodClassifyingMap y.1
        (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ y.2)) :
    ComplexUniformizationRel (generalLinearTwoFiniteAdelePrincipalLevel 3) x y := by
  have hn := normalizedIntegralPeriodPair_rel_of_classifier_eq
    (canonicalPeriodNormalizedHodge x) (canonicalPeriodNormalizedHodge y)
    (canonicalPeriodIntegralFactor x) (canonicalPeriodIntegralFactor y) he
  exact complexUniformizationRel_trans _
    (complexUniformizationRel_symm _ (canonicalPeriodNormalizedPair_rel x))
    (complexUniformizationRel_trans _ hn (canonicalPeriodNormalizedPair_rel y))

 theorem principalThreePeriodClassifyingMap_injective :
    Function.Injective principalThreePeriodClassifyingMap := by
  intro x y
  induction x using Quotient.inductionOn with
  | _ x =>
    induction y using Quotient.inductionOn with
    | _ y =>
      intro he
      exact Quotient.sound (complexUniformizationRel_of_adelicPeriodClassifyingMap_eq x y he)

#print axioms complexUniformizationRel_of_adelicPeriodClassifyingMap_eq
#print axioms principalThreePeriodClassifyingMap_injective
end VasiuICM.StandardModularPeriodUniformization

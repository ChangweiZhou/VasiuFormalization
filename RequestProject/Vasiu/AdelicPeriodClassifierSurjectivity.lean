import RequestProject.Vasiu.StandardModularMarkedPeriodSurjectivity
import RequestProject.Vasiu.StandardModularAdelicPeriodComparison

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-! Actual surjectivity from the proved period-model theorem and the exact
integral reduction map. No supplied uniformization or surjectivity premise. -/
noncomputable section
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularFineLevelThreeScheme
open StandardModularFullLevelReduction StandardModularHodgePeriod

 theorem principalThreePeriodClassifyingMap_surjective :
    Function.Surjective principalThreePeriodClassifyingMap := by
  intro phi
  obtain ⟨⟨J,g⟩,hg⟩ := residualPeriodClassifyingMap_surjective phi
  obtain ⟨k,hk⟩ := integralMatrixModThree_surjective g
  let e := GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ
    (A := RationalFiniteAdeleRing)
  let x : ComplexUniformizationPairs := (J,e.symm k.val)
  refine ⟨Quotient.mk (complexUniformizationSetoid
    (generalLinearTwoFiniteAdelePrincipalLevel 3)) x,?_⟩
  rw [principalThreePeriodClassifyingMap_mk]
  change adelicPeriodClassifyingMap J (e (e.symm k.val)) = phi
  rw [e.apply_symm_apply]
  have hf := adelicPeriodClassifyingMap_of_factorization J k.val 1 k (by simp)
  have hJ : rationalConjugateHodgePoint
      ((GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ).symm 1)⁻¹ J = J := by
    apply Subtype.ext
    simp [rationalConjugateHodgePoint]
  rw [hJ,hk] at hf
  exact hf.trans hg

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.principalThreePeriodClassifyingMap_surjective

import RequestProject.Vasiu.FiniteStageLocalDimensionBound
import RequestProject.Vasiu.ActualModularFiniteStageLocalArithmetic

noncomputable section
namespace VasiuICM.StandardModularIntegralComponentBase
open ModularCurveLiteralSemantics IsLocalRing StandardModularIntegralLevelThree
open StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p)
variable (i : ThreeDivisibleUnitDrinfeldLevel (basePrime p hp).localRing)
variable (Q : Ideal (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier)
variable [Q.IsPrime]

include h5 in
theorem actualModularFiniteStageLocal_dimension_le_two :
    ringKrullDim (Localization.AtPrime Q) ≤ 2 := by
  letI := modularBasePrime_discreteValuationRing p hp
  exact finiteStageLocal_dimension_le_two (basePrime p hp).localRing i Q
    (modularBasePrime_three_isUnit p hp h5)

theorem actualModularFiniteStageLocal_dimension_eq_height :
    ringKrullDim (Localization.AtPrime Q) = (Q.height : WithBot ℕ∞) :=
  IsLocalization.AtPrime.ringKrullDim_eq_height Q (Localization.AtPrime Q)

include h5 in
theorem actualModularFiniteStageLocal_dimension_eq_two
    (hd : 2 ≤ ringKrullDim (Localization.AtPrime Q)) :
    ringKrullDim (Localization.AtPrime Q) = 2 :=
  le_antisymm (actualModularFiniteStageLocal_dimension_le_two p hp h5 i Q) hd

include h5 in
theorem actualModularFiniteStageLocal_prime_not_mem_pred_pow :
    (p : Localization.AtPrime Q) ∉ maximalIdeal (Localization.AtPrime Q) ^ (p - 1) := by
  intro h
  have hh : 2 ≤ p - 1 := by omega
  exact actualModularFiniteStageLocal_prime_not_mem_square p hp h5 i Q
    (Ideal.pow_le_pow_right hh h)
end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularFiniteStageLocal_dimension_le_two
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularFiniteStageLocal_dimension_eq_height
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularFiniteStageLocal_dimension_eq_two
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularFiniteStageLocal_prime_not_mem_pred_pow

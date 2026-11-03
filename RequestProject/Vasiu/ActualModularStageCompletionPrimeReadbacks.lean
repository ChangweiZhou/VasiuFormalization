import RequestProject.Vasiu.ActualModularStageCompletionLocalRing

noncomputable section
namespace VasiuICM.StandardModularIntegralComponentBase
open ModularCurveLiteralSemantics IsLocalRing StandardModularIntegralLevelThree
open StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p)
variable (i : ThreeDivisibleUnitDrinfeldLevel (basePrime p hp).localRing)
variable (Q : Ideal (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier)
variable [Q.IsPrime]
local notation "L" => Localization.AtPrime Q
local notation "m" => maximalIdeal L
local notation "C" => AdicCompletion m L
local notation "J" => Ideal.map (algebraMap L C) m

theorem actualModularStageCompletion_prime_not_mem_maximal_square :
    letI := actualModularStageCompletion_localRing p hp h5 i Q
    (p : C) ∉ maximalIdeal C ^ 2 := by
  letI := actualModularStageCompletion_localRing p hp h5 i Q
  have hEq := actualModularStageCompletion_maximalIdeal_readback p hp h5 i Q
  have hpEq := congrArg (fun I : Ideal C => (p : C) ∉ I ^ 2) hEq
  exact hpEq.mpr (actualModularStageCompletion_prime_not_mem_square p hp h5 i Q)

theorem actualModularStageCompletion_prime_not_mem_maximal_pred_pow :
    letI := actualModularStageCompletion_localRing p hp h5 i Q
    (p : C) ∉ maximalIdeal C ^ (p - 1) := by
  letI := actualModularStageCompletion_localRing p hp h5 i Q
  have hEq := actualModularStageCompletion_maximalIdeal_readback p hp h5 i Q
  have hpEq := congrArg (fun I : Ideal C => (p : C) ∉ I ^ (p - 1)) hEq
  exact hpEq.mpr (actualModularStageCompletion_prime_not_mem_pred_pow p hp h5 i Q)
end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStageCompletion_prime_not_mem_maximal_square
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStageCompletion_prime_not_mem_maximal_pred_pow

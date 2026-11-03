import RequestProject.Vasiu.ActualModularFiniteStageLocalDimension
import RequestProject.Reuse.CompletionExtendedMaximalIdeal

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

include h5 in
theorem actualModularStageCompletion_extended_isMaximal : (J).IsMaximal := by
  letI : IsNoetherianRing L := actualModularFiniteStageLocal_noetherian p hp h5 i Q
  exact completion_extendedIdeal_isMaximal L m (m).fg_of_isNoetherianRing

theorem actualModularStageCompletion_power_reflection (n : ℕ) (x : L) :
    algebraMap L C x ∈ J ^ n ↔ x ∈ m ^ n :=
  completion_map_mem_extended_pow_iff L m n x

include h5 in
theorem actualModularStageCompletion_prime_not_mem_square : (p : C) ∉ J ^ 2 :=
  completion_natCast_not_mem_extended_pow L m p 2
    (actualModularFiniteStageLocal_prime_not_mem_square p hp h5 i Q)

include h5 in
theorem actualModularStageCompletion_prime_not_mem_pred_pow : (p : C) ∉ J ^ (p - 1) :=
  completion_natCast_not_mem_extended_pow L m p (p - 1)
    (actualModularFiniteStageLocal_prime_not_mem_pred_pow p hp h5 i Q)

include h5 in
theorem actualModularStageCompletion_selfComplete : IsAdicComplete J C := by
  letI : IsNoetherianRing L := actualModularFiniteStageLocal_noetherian p hp h5 i Q
  exact PinnedCompletion.selfComplete_of_fg m (m).fg_of_isNoetherianRing

include h5 in
theorem actualModularStageCompletion_flat : Module.Flat L C := by
  letI : IsNoetherianRing L := actualModularFiniteStageLocal_noetherian p hp h5 i Q
  infer_instance
end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStageCompletion_extended_isMaximal
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStageCompletion_power_reflection
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStageCompletion_prime_not_mem_square
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStageCompletion_prime_not_mem_pred_pow
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStageCompletion_selfComplete
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStageCompletion_flat

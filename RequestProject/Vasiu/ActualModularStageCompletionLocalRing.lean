import RequestProject.Vasiu.ActualModularStageCompletionArithmetic
import RequestProject.Reuse.CompletionLocalRingData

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

/-- The same actual stage completion is local, with no replacement carrier. -/
def actualModularStageCompletion_localRing : IsLocalRing C := by
  letI := actualModularStageCompletion_extended_isMaximal p hp h5 i Q
  letI := actualModularStageCompletion_selfComplete p hp h5 i Q
  exact isLocalRing_of_isAdicComplete_maximal J

theorem actualModularStageCompletion_maximalIdeal_readback :
    letI := actualModularStageCompletion_localRing p hp h5 i Q
    maximalIdeal C = J := by
  letI := actualModularStageCompletion_localRing p hp h5 i Q
  exact (IsLocalRing.eq_maximalIdeal
    (actualModularStageCompletion_extended_isMaximal p hp h5 i Q)).symm

end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStageCompletion_localRing
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStageCompletion_maximalIdeal_readback

import RequestProject.Vasiu.ActualModularStageWittCoefficientEmbedding
import RequestProject.Vasiu.ActualModularStageCompletionParameterGenerators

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


theorem actualModularStageCompletion_maximalComplete :
    letI := actualModularStageCompletion_localRing p hp h5 i Q
    IsAdicComplete (maximalIdeal C) C := by
  letI := actualModularStageCompletion_localRing p hp h5 i Q
  exact Eq.mpr (congrArg (fun I : Ideal C => IsAdicComplete I C)
    (actualModularStageCompletion_maximalIdeal_readback p hp h5 i Q))
    (actualModularStageCompletion_selfComplete p hp h5 i Q)

end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStageCompletion_maximalComplete

import RequestProject.Vasiu.ActualModularStageCompletionLocalRing
import Mathlib.RingTheory.Henselian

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
theorem actualModularStageCompletion_henselian :
    letI := actualModularStageCompletion_localRing p hp h5 i Q
    HenselianRing C (maximalIdeal C) := by
  letI := actualModularStageCompletion_localRing p hp h5 i Q
  letI := actualModularStageCompletion_selfComplete p hp h5 i Q
  have hj : HenselianRing C J := inferInstance
  have he := congrArg (fun I : Ideal C => HenselianRing C I)
    (actualModularStageCompletion_maximalIdeal_readback p hp h5 i Q)
  exact he.mpr hj
end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStageCompletion_henselian

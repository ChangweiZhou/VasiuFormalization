import RequestProject.Vasiu.ActualModularStageCompletionNumerical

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
theorem actualModularStageCompletion_dimension_eq :
    ringKrullDim C = ringKrullDim L := by
  letI := actualModularStageCompletion_localRing p hp h5 i Q
  have hheight := actualModularStageCompletion_maximalIdeal_height p hp h5 i Q
  have hc := congrArg (fun n : ℕ∞ => (n : WithBot ℕ∞)) hheight
  exact (IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := C)).symm.trans
    (hc.trans (IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := L)))

include h5 in
theorem actualModularStageCompletion_dimension_le_two : ringKrullDim C ≤ 2 :=
  (actualModularStageCompletion_dimension_eq p hp h5 i Q).le.trans
    (actualModularFiniteStageLocal_dimension_le_two p hp h5 i Q)
end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStageCompletion_dimension_eq
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStageCompletion_dimension_le_two

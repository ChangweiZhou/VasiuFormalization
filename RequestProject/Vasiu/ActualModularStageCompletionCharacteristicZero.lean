import RequestProject.Vasiu.ActualModularStageCompletionNumerical
import RequestProject.Vasiu.ActualModularStageLocalMixedCharacteristic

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
theorem actualModularStageCompletion_faithfullyFlat : Module.FaithfullyFlat L C := by
  letI := actualModularStageCompletion_localRing p hp h5 i Q
  letI := actualModularStageCompletion_flat p hp h5 i Q
  letI := actualModularStageCompletion_isLocalHom p hp h5 i Q
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom

include h5 in
theorem actualModularStageCompletion_charZero : CharZero C := by
  letI := actualModularStageLocal_charZero p hp i Q h5
  letI := actualModularStageCompletion_faithfullyFlat p hp h5 i Q
  exact Algebra.charZero_of_charZero L C
end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStageCompletion_faithfullyFlat
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStageCompletion_charZero

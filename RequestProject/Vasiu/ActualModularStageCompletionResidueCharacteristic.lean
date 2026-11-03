import RequestProject.Vasiu.ActualModularStageCompletionResidueEquiv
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

theorem actualModularStageCompletion_residue_charP
    (hpQ : (p : (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier) ∈ Q) :
    letI := actualModularStageCompletion_localRing p hp h5 i Q
    CharP (ResidueField C) p := by
  letI := actualModularStageCompletion_localRing p hp h5 i Q
  letI := actualModularStageLocal_residue_charP p hp i Q hpQ
  apply (CharP.charP_iff_prime_eq_zero hp).mpr
  apply (actualModularStageCompletion_residueEquiv p hp h5 i Q).injective
  simp only [map_natCast, map_zero, CharP.cast_eq_zero]
end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStageCompletion_residue_charP

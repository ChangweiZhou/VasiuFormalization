import RequestProject.Vasiu.ActualModularStageCompletionNoetherian
import RequestProject.Reuse.CompletionExtendedResidueEquiv
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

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

/-- The literal completion has exactly the original local residue field. -/
def actualModularStageCompletion_residueEquiv :
    letI := actualModularStageCompletion_localRing p hp h5 i Q
    ResidueField C ≃+* ResidueField L := by
  letI := actualModularStageCompletion_localRing p hp h5 i Q
  letI := actualModularFiniteStageLocal_noetherian p hp h5 i Q
  exact (Ideal.quotEquivOfEq
    (actualModularStageCompletion_maximalIdeal_readback p hp h5 i Q)).trans
      (completionExtendedResidueEquiv L m (m).fg_of_isNoetherianRing)

theorem actualModularStageCompletion_residueEquiv_residue (x : C) :
    letI := actualModularStageCompletion_localRing p hp h5 i Q
    actualModularStageCompletion_residueEquiv p hp h5 i Q (residue C x) =
      AdicCompletion.evalOneₐ m x := by
  letI := actualModularStageCompletion_localRing p hp h5 i Q
  rfl

theorem actualModularStageCompletion_residueEquiv_algebraMap (a : L) :
    letI := actualModularStageCompletion_localRing p hp h5 i Q
    actualModularStageCompletion_residueEquiv p hp h5 i Q
      (residue C (algebraMap L C a)) = residue L a := by
  letI := actualModularStageCompletion_localRing p hp h5 i Q
  rw [actualModularStageCompletion_residueEquiv_residue, AlgHom.commutes]
  rfl
end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStageCompletion_residueEquiv
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStageCompletion_residueEquiv_residue
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStageCompletion_residueEquiv_algebraMap

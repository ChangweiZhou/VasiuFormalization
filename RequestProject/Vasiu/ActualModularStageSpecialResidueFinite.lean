import RequestProject.Vasiu.ActualModularStageParameterResidueFinite
import RequestProject.Reuse.FiniteStageResidueFiniteTransfer
import RequestProject.Vasiu.ActualModularStageCompletionResidueCharacteristic
import Mathlib.FieldTheory.Perfect

noncomputable section
namespace VasiuICM.StandardModularIntegralComponentBase
open ModularCurveLiteralSemantics IsLocalRing Polynomial
open StandardModularIntegralLevelThree StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p)
variable (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing))
variable (Q : Ideal (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing) i.val i.property).carrier) [Q.IsPrime]

include h5 in
theorem actualModularStage_specialDimTwo_residue_finite
    (hpQ : (p : (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier) ∈ Q)
    (hd : 2 ≤ ringKrullDim (Localization.AtPrime Q)) :
    Finite (ResidueField (Localization.AtPrime Q)) := by
  letI := actualModularStage_parameterResidue_finite p hp h5 i Q hpQ hd
  exact finiteStage_residue_finite_of_parameter (basePrime p hp).localRing i Q
    (modularBasePrime_three_isUnit p hp h5)

include h5 in
theorem actualModularStageCompletion_specialDimTwo_residue_finite
    (hpQ : (p : (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier) ∈ Q)
    (hd : 2 ≤ ringKrullDim (Localization.AtPrime Q)) :
    letI := actualModularStageCompletion_localRing p hp h5 i Q
    Finite (ResidueField (AdicCompletion (maximalIdeal (Localization.AtPrime Q)) (Localization.AtPrime Q))) := by
  letI := actualModularStageCompletion_localRing p hp h5 i Q
  letI := actualModularStage_specialDimTwo_residue_finite p hp h5 i Q hpQ hd
  exact Finite.of_injective (actualModularStageCompletion_residueEquiv p hp h5 i Q)
    (actualModularStageCompletion_residueEquiv p hp h5 i Q).injective

end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStage_specialDimTwo_residue_finite
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStageCompletion_specialDimTwo_residue_finite

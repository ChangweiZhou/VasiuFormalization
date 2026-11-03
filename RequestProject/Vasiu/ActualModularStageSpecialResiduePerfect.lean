import RequestProject.Vasiu.ActualModularStageSpecialResidueFinite
noncomputable section
namespace VasiuICM.StandardModularIntegralComponentBase
open ModularCurveLiteralSemantics IsLocalRing Polynomial
open StandardModularIntegralLevelThree StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p)
variable (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing))
variable (Q : Ideal (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing) i.val i.property).carrier) [Q.IsPrime]

include h5 in
theorem actualModularStageCompletion_specialDimTwo_residue_perfect
    (hpQ : (p : (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier) ∈ Q)
    (hd : 2 ≤ ringKrullDim (Localization.AtPrime Q)) :
    letI := actualModularStageCompletion_localRing p hp h5 i Q
    letI := actualModularStageCompletion_residue_charP p hp h5 i Q hpQ
    letI : Fact p.Prime := ⟨hp⟩
    PerfectRing (ResidueField (AdicCompletion (maximalIdeal (Localization.AtPrime Q)) (Localization.AtPrime Q))) p := by
  letI := actualModularStageCompletion_localRing p hp h5 i Q
  letI := actualModularStageCompletion_specialDimTwo_residue_finite p hp h5 i Q hpQ hd
  letI := actualModularStageCompletion_residue_charP p hp h5 i Q hpQ
  letI : Fact p.Prime := ⟨hp⟩
  infer_instance
end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStageCompletion_specialDimTwo_residue_perfect

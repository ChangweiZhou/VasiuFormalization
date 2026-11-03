import RequestProject.Vasiu.ActualModularStageSamePolynomialWittRoot
import RequestProject.Vasiu.ActualModularStageCoefficientCompletionMap
import RequestProject.Reuse.CompletionPrincipalInjection
import RequestProject.Reuse.WittEtaleCoefficientEmbedding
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


include h5 in
theorem actualModularStageCompletion_wittCoefficientEmbedding
    (hpQ : (p : (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier) ∈ Q)
    (hd : 2 ≤ ringKrullDim L) :
    letI := actualModularStageCompletion_localRing p hp h5 i Q
    letI := actualModularStageCompletion_residue_charP p hp h5 i Q hpQ
    letI : Fact p.Prime := ⟨hp⟩
    ∃ ι : WittVector p (ResidueField C) →+* C,
      Function.Injective ι ∧ (residue C).comp ι = WittVector.constantCoeff := by
  letI := actualModularStageCompletion_localRing p hp h5 i Q
  letI := actualModularStageCompletion_residue_charP p hp h5 i Q hpQ
  letI := actualModularStageCompletion_charZero p hp h5 i Q
  letI : Fact p.Prime := ⟨hp⟩
  letI := actualModularStageCompletion_specialDimTwo_residue_perfect p hp h5 i Q hpQ hd
  have hprod := actualModularStageCompletion_samePolynomialWittRoot p hp h5 i Q hpQ hd
  obtain ⟨F, a, ha, hF, hu, hirr, hs, w, hw, hwu, hc, he, hk⟩ := hprod
  letI := monicIntegerEtaleResiduePrime_isPrime C F hF a ha hu
  let T := Localization.AtPrime (monicIntegerEtaleResiduePrime C F hF a ha hu)
  let c := actualModularStageCoefficientCompletionMap p hp h5 i Q F hF a ha hu
  have hm := intLocalizedEtalePoint_maximalIdeal C F hF a ha hu p hp
  have hinj := completionPrincipal_natCastMap_injective T C p hp.ne_zero hm c
  have hread := actualModularStageCoefficientCompletionMap_comp p hp h5 i Q F hF a ha hu
  exact ⟨wittEtaleCoefficientEmbedding C p F hF a ha hu w hw hwu hc c hs,
    wittEtaleCoefficientEmbedding_injective C p F hF a ha hu w hw hwu hc c hs hinj,
    wittEtaleCoefficientEmbedding_residue C p F hF a ha hu w hw hwu hc c hread hs⟩
end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStageCompletion_wittCoefficientEmbedding

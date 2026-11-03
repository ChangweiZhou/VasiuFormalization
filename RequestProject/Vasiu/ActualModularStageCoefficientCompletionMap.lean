import RequestProject.Vasiu.ActualModularStageCompletionEtaleEmbedding
import RequestProject.Vasiu.ActualModularStageCompletionEtaleLocalArithmetic
import RequestProject.Reuse.MonicIntegerEtaleLocalDVR
import RequestProject.Reuse.LocalMapCompletionExtension
import RequestProject.Vasiu.ActualModularStageCompletionEtaleDVR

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

variable (F : Polynomial ℤ) (hF : F.Monic) (a : AdicCompletion (maximalIdeal (Localization.AtPrime Q)) (Localization.AtPrime Q))
variable (ha : (F.map (Int.castRingHom (AdicCompletion (maximalIdeal (Localization.AtPrime Q)) (Localization.AtPrime Q)))).IsRoot a)
variable (hu : IsUnit ((F.map (Int.castRingHom (AdicCompletion (maximalIdeal (Localization.AtPrime Q)) (Localization.AtPrime Q)))).derivative.eval a))

def actualModularStageCoefficientCompletionMap :
    letI := actualModularStageCompletion_localRing p hp h5 i Q
    letI := monicIntegerEtaleResiduePrime_isPrime C F hF a ha hu
    AdicCompletion
      (maximalIdeal (Localization.AtPrime (monicIntegerEtaleResiduePrime C F hF a ha hu)))
      (Localization.AtPrime (monicIntegerEtaleResiduePrime C F hF a ha hu)) →+* C := by
  letI := actualModularStageCompletion_localRing p hp h5 i Q
  letI := monicIntegerEtaleResiduePrime_isPrime C F hF a ha hu
  letI := actualModularStageCompletion_selfComplete p hp h5 i Q
  letI := monicIntegerEtaleLocalMap_isLocalHom C F hF a ha hu
  exact localMapCompletionExtension J
    (actualModularStageCompletion_maximalIdeal_readback p hp h5 i Q)
    (monicIntegerEtaleLocalMap C F hF a ha hu)

theorem actualModularStageCoefficientCompletionMap_comp :
    letI := actualModularStageCompletion_localRing p hp h5 i Q
    letI := monicIntegerEtaleResiduePrime_isPrime C F hF a ha hu
    (actualModularStageCoefficientCompletionMap p hp h5 i Q F hF a ha hu).comp
      (algebraMap (Localization.AtPrime (monicIntegerEtaleResiduePrime C F hF a ha hu))
        (AdicCompletion
          (maximalIdeal (Localization.AtPrime (monicIntegerEtaleResiduePrime C F hF a ha hu)))
          (Localization.AtPrime (monicIntegerEtaleResiduePrime C F hF a ha hu)))) =
      monicIntegerEtaleLocalMap C F hF a ha hu := by
  letI := actualModularStageCompletion_localRing p hp h5 i Q
  letI := monicIntegerEtaleResiduePrime_isPrime C F hF a ha hu
  letI := actualModularStageCompletion_selfComplete p hp h5 i Q
  letI := monicIntegerEtaleLocalMap_isLocalHom C F hF a ha hu
  exact localMapCompletionExtension_comp J
    (actualModularStageCompletion_maximalIdeal_readback p hp h5 i Q)
    (monicIntegerEtaleLocalMap C F hF a ha hu)
end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStageCoefficientCompletionMap
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStageCoefficientCompletionMap_comp

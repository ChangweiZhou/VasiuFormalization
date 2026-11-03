import RequestProject.Vasiu.ActualModularStageCompletionEtaleEmbedding
import RequestProject.Vasiu.ActualModularStageCompletionEtaleLocalArithmetic
import RequestProject.Reuse.MonicIntegerEtaleLocalDVR
import RequestProject.Vasiu.ActualModularStageCoefficientCompletionMap
import RequestProject.Vasiu.ActualModularStageCoefficientCompletion
import RequestProject.Reuse.CompletionPrincipalInjection
import RequestProject.Reuse.CompletionPrincipalDVR
import RequestProject.Vasiu.ActualModularStageCoefficientCompletionEmbedding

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
theorem actualModularStageCompletion_completedCoefficientDVR
    (hpQ : (p : (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier) ∈ Q)
    (hd : 2 ≤ ringKrullDim L) :
    letI := actualModularStageCompletion_localRing p hp h5 i Q
    letI := actualModularStageCompletion_residue_charP p hp h5 i Q hpQ
    ∃ F : Polynomial ℤ, ∃ a : C,
    ∃ ha : (F.map (Int.castRingHom C)).IsRoot a, ∃ hF : F.Monic,
    ∃ hu : IsUnit ((F.map (Int.castRingHom C)).derivative.eval a),
    ∃ hm : (monicIntegerEtaleResiduePrime C F hF a ha hu).IsMaximal,
    letI := hm;
      ∃ hdom : IsDomain (Localization.AtPrime (monicIntegerEtaleResiduePrime C F hF a ha hu)),
      letI := hdom;
      IsDiscreteValuationRing (Localization.AtPrime (monicIntegerEtaleResiduePrime C F hF a ha hu)) ∧
      ∃ e : AdicCompletion
        (maximalIdeal (Localization.AtPrime (monicIntegerEtaleResiduePrime C F hF a ha hu)))
        (Localization.AtPrime (monicIntegerEtaleResiduePrime C F hF a ha hu)) →+* C,
      ∃ hcompletedDomain : IsDomain (AdicCompletion
        (maximalIdeal (Localization.AtPrime (monicIntegerEtaleResiduePrime C F hF a ha hu)))
        (Localization.AtPrime (monicIntegerEtaleResiduePrime C F hF a ha hu))),
      letI := hcompletedDomain;
      IsDiscreteValuationRing (AdicCompletion
        (maximalIdeal (Localization.AtPrime (monicIntegerEtaleResiduePrime C F hF a ha hu)))
        (Localization.AtPrime (monicIntegerEtaleResiduePrime C F hF a ha hu))) ∧
      Function.Injective e ∧
      e = actualModularStageCoefficientCompletionMap p hp h5 i Q F hF a ha hu ∧
      e.comp (algebraMap (Localization.AtPrime (monicIntegerEtaleResiduePrime C F hF a ha hu))
        (AdicCompletion
          (maximalIdeal (Localization.AtPrime (monicIntegerEtaleResiduePrime C F hF a ha hu)))
          (Localization.AtPrime (monicIntegerEtaleResiduePrime C F hF a ha hu)))) =
        monicIntegerEtaleLocalMap C F hF a ha hu ∧
      Function.Injective (monicIntegerEtaleLocalMap C F hF a ha hu) ∧
      maximalIdeal (Localization.AtPrime (monicIntegerEtaleResiduePrime C F hF a ha hu)) =
        Ideal.span {(p : Localization.AtPrime (monicIntegerEtaleResiduePrime C F hF a ha hu))} ∧
      (monicIntegerEtaleLocalMap C F hF a ha hu).comp
        (modularEtalePointBaseMap p hp C F hF a ha hu) = actualModularStageCompletionBaseMap p hp i Q := by
  letI := actualModularStageCompletion_localRing p hp h5 i Q
  letI := actualModularStageCompletion_residue_charP p hp h5 i Q hpQ
  letI := actualModularStageCompletion_charZero p hp h5 i Q
  have hprod := actualModularStageCompletion_coefficientCompletion_embedding p hp h5 i Q hpQ hd
  obtain ⟨F, a, ha, hF, hu, hm, hdom, hdvr, e, heinj, he, hcomp, hinj, hmax, hbase⟩ := hprod
  letI := hm
  let hcompletedDomain := completionPrincipalDomain _ C p hp.ne_zero hmax e
  refine ⟨F, a, ha, hF, hu, hm, hdom, hdvr, e, hcompletedDomain, ?_,
    heinj, he, hcomp, hinj, hmax, hbase⟩
  exact completionPrincipal_dvr _ C p hp.ne_zero hmax e
end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStageCompletion_completedCoefficientDVR

import RequestProject.Vasiu.ActualModularStageCompletionHenselian
import RequestProject.Vasiu.ActualModularStageSpecialResidueFinite
import RequestProject.Vasiu.StandardModularEtalePointBaseMap
import RequestProject.Vasiu.ActualModularStageCompletionEtaleLocalPoint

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

local notation "O" => ReflexPrimeDatum.localRing (basePrime p hp)
local notation "D" => OriginalPrescribedDrinfeldAlgebra.carrier (originalPrescribedDrinfeldAlgebra O i.val i.property)

def actualModularStageCompletionBaseMap : O →+* C :=
  (algebraMap L C).comp ((algebraMap D L).comp
    ((algebraMap (CoordinateRing O) D).comp (algebraMap O (CoordinateRing O))))

include h5 in
theorem actualModularStageCompletion_etaleLocalArithmetic
    (hpQ : (p : D) ∈ Q) (hd : 2 ≤ ringKrullDim L) :
    letI := actualModularStageCompletion_localRing p hp h5 i Q
    letI := actualModularStageCompletion_residue_charP p hp h5 i Q hpQ
    ∃ F : Polynomial ℤ, ∃ a : C,
    ∃ ha : (F.map (Int.castRingHom C)).IsRoot a, ∃ hF : F.Monic,
    ∃ hu : IsUnit ((F.map (Int.castRingHom C)).derivative.eval a),
    ∃ hm : (monicIntegerEtaleResiduePrime C F hF a ha hu).IsMaximal,
    letI := hm;
      Function.Surjective (monicIntegerEtaleResidueMap C F hF a ha hu) ∧
      maximalIdeal (Localization.AtPrime (monicIntegerEtaleResiduePrime C F hF a ha hu)) =
        Ideal.span {(p : Localization.AtPrime (monicIntegerEtaleResiduePrime C F hF a ha hu))} ∧
      IsLocalHom (modularEtalePointBaseMap p hp C F hF a ha hu) ∧
      (monicIntegerEtaleLocalMap C F hF a ha hu).comp
        (modularEtalePointBaseMap p hp C F hF a ha hu) = actualModularStageCompletionBaseMap p hp i Q := by
  letI := actualModularStageCompletion_localRing p hp h5 i Q
  letI := actualModularStageCompletion_residue_charP p hp h5 i Q hpQ
  have hd' := actualModularStageCompletion_etaleLocalPoint p hp h5 i Q hpQ hd
  obtain ⟨α, F, a, ha, hF, hu, hs, hm, _⟩ := hd'
  refine ⟨F, a, ha, hF, hu, hm, ?_⟩
  letI := hm
  exact ⟨hs, intLocalizedEtalePoint_maximalIdeal C F hF a ha hu p hp,
    modularEtalePointBaseMap_isLocalHom p hp C F hF a ha hu,
    modularEtalePointBaseMap_target p hp C F hF a ha hu _⟩
end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStageCompletionBaseMap
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStageCompletion_etaleLocalArithmetic

import RequestProject.Vasiu.ActualModularStageCompletionEtaleLocalPoint
import RequestProject.Reuse.MonicIntegerEtaleInjective
import RequestProject.Vasiu.ActualModularStageCompletionCharacteristicZero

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
theorem actualModularStageCompletion_etaleLocalEmbedding
    (hpQ : (p : (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier) ∈ Q)
    (hd : 2 ≤ ringKrullDim L) :
    letI := actualModularStageCompletion_localRing p hp h5 i Q
    ∃ F : Polynomial ℤ, ∃ a : C,
    ∃ ha : (F.map (Int.castRingHom C)).IsRoot a, ∃ hF : F.Monic,
    ∃ hu : IsUnit ((F.map (Int.castRingHom C)).derivative.eval a),
      Irreducible F ∧
      Function.Surjective (monicIntegerEtaleResidueMap C F hF a ha hu) ∧
      Function.Injective (monicIntegerEtaleLocalMap C F hF a ha hu) := by
  letI := actualModularStageCompletion_localRing p hp h5 i Q
  letI := actualModularStageCompletion_residue_charP p hp h5 i Q hpQ
  letI : Fact p.Prime := ⟨hp⟩
  letI := actualModularStageCompletion_specialDimTwo_residue_finite p hp h5 i Q hpQ hd
  letI := actualModularStageCompletion_charZero p hp h5 i Q
  letI : Algebra (ZMod p) (ResidueField C) := ZMod.algebra (ResidueField C) p
  have hprod := actualModularStageCompletion_etaleLocalPoint p hp h5 i Q hpQ hd
  obtain ⟨α, F, a, ha, hF, hu, hs, hm, hα, hmin, _⟩ := hprod
  have hirr := monicInteger_irreducible_of_residue_minpoly p (ResidueField C) F hF α hmin
  exact ⟨F, a, ha, hF, hu, hirr, hs, monicIntegerEtaleLocalMap_injective C F hF hirr a ha hu⟩
end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStageCompletion_etaleLocalEmbedding

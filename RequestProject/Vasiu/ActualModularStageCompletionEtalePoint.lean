import RequestProject.Vasiu.ActualModularStageCompletionHenselian
import RequestProject.Vasiu.ActualModularStageSpecialResidueFinite
import RequestProject.Reuse.HenselianFiniteEtaleResiduePoint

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
theorem actualModularStageCompletion_etaleResiduePoint
    (hpQ : (p : (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier) ∈ Q)
    (hd : 2 ≤ ringKrullDim L) :
    letI := actualModularStageCompletion_localRing p hp h5 i Q
    letI := actualModularStageCompletion_residue_charP p hp h5 i Q hpQ
    letI : Fact p.Prime := ⟨hp⟩
    letI : Algebra (ZMod p) (ResidueField C) := ZMod.algebra (ResidueField C) p
    ∃ α : ResidueField C, ∃ F : Polynomial ℤ, ∃ a : C,
    ∃ ha : (F.map (Int.castRingHom C)).IsRoot a, ∃ hF : F.Monic,
    ∃ hu : IsUnit ((F.map (Int.castRingHom C)).derivative.eval a),
      IntermediateField.adjoin (ZMod p) {α} = ⊤ ∧
      F.map (Int.castRingHom (ZMod p)) = minpoly (ZMod p) α ∧ residue C a = α ∧
      Algebra.Etale ℤ (monicIntegerEtalePair F hF).Ring ∧
      Function.Surjective (monicIntegerEtaleResidueMap C F hF a ha hu) ∧
      (monicIntegerEtaleResiduePrime C F hF a ha hu).IsMaximal ∧
      (p : (monicIntegerEtalePair F hF).Ring) ∈ monicIntegerEtaleResiduePrime C F hF a ha hu := by
  letI := actualModularStageCompletion_localRing p hp h5 i Q
  letI := actualModularStageCompletion_residue_charP p hp h5 i Q hpQ
  letI : Fact p.Prime := ⟨hp⟩
  letI := actualModularStageCompletion_specialDimTwo_residue_finite p hp h5 i Q hpQ hd
  letI := actualModularStageCompletion_henselian p hp h5 i Q
  exact henselianFiniteResidue_etalePoint C p
end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStageCompletion_etaleResiduePoint

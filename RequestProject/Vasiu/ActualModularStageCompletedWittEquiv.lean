import RequestProject.Vasiu.ActualModularStageSamePolynomialWittRoot
import RequestProject.Reuse.WittEtaleCompletedEquiv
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
theorem actualModularStageCompletion_completedWittEquiv
    (hpQ : (p : (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier) ∈ Q)
    (hd : 2 ≤ ringKrullDim L) :
    letI := actualModularStageCompletion_localRing p hp h5 i Q
    letI := actualModularStageCompletion_residue_charP p hp h5 i Q hpQ
    letI : Fact p.Prime := ⟨hp⟩
    letI := actualModularStageCompletion_specialDimTwo_residue_perfect p hp h5 i Q hpQ hd
    ∃ F : Polynomial ℤ, ∃ a : C,
    ∃ ha : (F.map (Int.castRingHom C)).IsRoot a, ∃ hF : F.Monic,
    ∃ hu : IsUnit ((F.map (Int.castRingHom C)).derivative.eval a),
    Irreducible F ∧ Function.Surjective (monicIntegerEtaleResidueMap C F hF a ha hu) ∧
    ∃ w : WittVector p (ResidueField C),
    ∃ hw : (F.map (Int.castRingHom (WittVector p (ResidueField C)))).IsRoot w,
    ∃ hwu : IsUnit ((F.map (Int.castRingHom (WittVector p (ResidueField C)))).derivative.eval w),
      ∃ hc : WittVector.constantCoeff w = residue C a,
      letI := monicIntegerEtaleResiduePrime_isPrime C F hF a ha hu
      ∃ e : AdicCompletion
          (maximalIdeal (Localization.AtPrime (monicIntegerEtaleResiduePrime C F hF a ha hu)))
          (Localization.AtPrime (monicIntegerEtaleResiduePrime C F hF a ha hu)) ≃+*
          WittVector p (ResidueField C),
        e.toRingHom = wittEtaleCompletedMap C p F hF a ha hu w hw hwu hc ∧
        ∀ z : (monicIntegerEtalePair F hF).Ring,
          WittVector.constantCoeff (e
            (AdicCompletion.of _ _ (algebraMap _ _ z))) =
              monicIntegerEtaleResidueMap C F hF a ha hu z := by
  letI := actualModularStageCompletion_localRing p hp h5 i Q
  letI := actualModularStageCompletion_residue_charP p hp h5 i Q hpQ
  letI : Fact p.Prime := ⟨hp⟩
  letI := actualModularStageCompletion_specialDimTwo_residue_perfect p hp h5 i Q hpQ hd
  have hprod := actualModularStageCompletion_samePolynomialWittRoot p hp h5 i Q hpQ hd
  obtain ⟨F, a, ha, hF, hu, hirr, hs, w, hw, hwu, hc, he, hk⟩ := hprod
  letI := monicIntegerEtaleResiduePrime_isPrime C F hF a ha hu
  exact ⟨F, a, ha, hF, hu, hirr, hs, w, hw, hwu, hc,
    wittEtaleCompletedEquiv C p F hF a ha hu w hw hwu hc hs, rfl,
    fun z => wittEtaleCompletedMap_numerator C p F hF a ha hu w hw hwu hc z⟩
end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStageCompletion_completedWittEquiv

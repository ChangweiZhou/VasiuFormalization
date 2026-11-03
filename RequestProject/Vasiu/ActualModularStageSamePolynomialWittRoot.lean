import RequestProject.Vasiu.ActualModularStageCompletionEtaleLocalPoint
import RequestProject.Reuse.MonicIntegerEtaleInjective
import RequestProject.Vasiu.ActualModularStageCompletionCharacteristicZero
import RequestProject.Vasiu.ActualModularStageCompletionEtaleEmbedding
import RequestProject.Vasiu.ActualModularStageSpecialResiduePerfect
import RequestProject.Reuse.WittEtaleResidueReadback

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
theorem actualModularStageCompletion_samePolynomialWittRoot
    (hpQ : (p : (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier) ∈ Q)
    (hd : 2 ≤ ringKrullDim L) :
    letI := actualModularStageCompletion_localRing p hp h5 i Q
    letI := actualModularStageCompletion_residue_charP p hp h5 i Q hpQ
    letI : Fact p.Prime := ⟨hp⟩
    ∃ F : Polynomial ℤ, ∃ a : C,
    ∃ ha : (F.map (Int.castRingHom C)).IsRoot a, ∃ hF : F.Monic,
    ∃ hu : IsUnit ((F.map (Int.castRingHom C)).derivative.eval a),
    Irreducible F ∧ Function.Surjective (monicIntegerEtaleResidueMap C F hF a ha hu) ∧
    ∃ w : WittVector p (ResidueField C),
    ∃ hw : (F.map (Int.castRingHom (WittVector p (ResidueField C)))).IsRoot w,
    ∃ hwu : IsUnit ((F.map (Int.castRingHom (WittVector p (ResidueField C)))).derivative.eval w),
      WittVector.constantCoeff w = residue C a ∧
      (WittVector.constantCoeff : WittVector p (ResidueField C) →+* ResidueField C).comp
        (monicIntegerEtaleRootMap _ F hF w hw hwu).toRingHom =
        monicIntegerEtaleResidueMap C F hF a ha hu ∧
      RingHom.ker ((WittVector.constantCoeff : WittVector p (ResidueField C) →+* ResidueField C).comp
        (monicIntegerEtaleRootMap _ F hF w hw hwu).toRingHom) =
        monicIntegerEtaleResiduePrime C F hF a ha hu := by
  letI := actualModularStageCompletion_localRing p hp h5 i Q
  letI := actualModularStageCompletion_residue_charP p hp h5 i Q hpQ
  letI : Fact p.Prime := ⟨hp⟩
  letI := actualModularStageCompletion_specialDimTwo_residue_perfect p hp h5 i Q hpQ hd
  have hprod := actualModularStageCompletion_etaleLocalEmbedding p hp h5 i Q hpQ hd
  obtain ⟨F, a, ha, hF, hu, hirr, hs, hinj⟩ := hprod
  have hwprod := wittRoot_sameResidue C p F hF a ha hu
  obtain ⟨w, hw, hc, hwu⟩ := hwprod
  exact ⟨F, a, ha, hF, hu, hirr, hs, w, hw, hwu, hc,
    wittEtale_constantCoeff_map C p F hF a ha hu w hw hwu hc,
    wittEtale_residue_kernel C p F hF a ha hu w hw hwu hc⟩
end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStageCompletion_samePolynomialWittRoot

import RequestProject.Vasiu.ActualModularStageRegularPair
import RequestProject.Vasiu.ActualModularStageChartValues

noncomputable section
namespace VasiuICM.StandardModularIntegralComponentBase
open ModularCurveLiteralSemantics IsLocalRing Polynomial
open CategoryTheory AlgebraicGeometry
open StandardModularIntegralLevelThree StandardModularUniversalProjectiveCurve

/-- Native basic charts on the genuine punctured spectrum of the same actual finite-stage local ring. -/
theorem actualModularStage_exists_native_charts
    (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p)
    (i : ThreeDivisibleUnitDrinfeldLevel (basePrime p hp).localRing)
    (Q : Ideal (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier)
    [Q.IsPrime]
    (hpQ : (p : (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier) ∈ Q)
    (hd : 2 ≤ ringKrullDim (Localization.AtPrime Q)) :
    ∃ f : Polynomial (basePrime p hp).localRing,
      coefficientParameterPrime (basePrime p hp).localRing
        (finiteStageCoefficientPrime (basePrime p hp).localRing i Q) =
          Ideal.span {(p : Polynomial (basePrime p hp).localRing), f} ∧
      let yc := coefficientParameterLocalMap (basePrime p hp).localRing
        (finiteStageCoefficientPrime (basePrime p hp).localRing i Q)
        (algebraMap (Polynomial (basePrime p hp).localRing)
          (CoefficientParameterLocalRing (basePrime p hp).localRing
            (finiteStageCoefficientPrime (basePrime p hp).localRing i Q)) f)
      let y := finiteStageCoefficientLocalMap (basePrime p hp).localRing i Q yc
      maximalIdeal (Localization.AtPrime Q) = Ideal.span {(p : Localization.AtPrime Q), y} ∧
      (pairOpen (CommRingCat.of (Localization.AtPrime Q)) (p : Localization.AtPrime Q) y :
        Set (Spec (CommRingCat.of (Localization.AtPrime Q)))) =
        {q | q ≠ IsLocalRing.closedPoint (Localization.AtPrime Q)} ∧
      Nonempty (Localization.Away (p : Localization.AtPrime Q) ≃+*
        Γ(pairOpen (CommRingCat.of (Localization.AtPrime Q)) (p : Localization.AtPrime Q) y,
          pairLeftAffine (CommRingCat.of (Localization.AtPrime Q)) (p : Localization.AtPrime Q) y)) ∧
      Nonempty (Localization.Away y ≃+*
        Γ(pairOpen (CommRingCat.of (Localization.AtPrime Q)) (p : Localization.AtPrime Q) y,
          pairRightAffine (CommRingCat.of (Localization.AtPrime Q)) (p : Localization.AtPrime Q) y)) := by
  have hdonor := actualModularStage_exists_regular_pair p hp h5 i Q hpQ hd
  rcases hdonor with ⟨f, hf⟩
  refine ⟨f, hf.1, ?_⟩
  dsimp only at hf ⊢
  have hs := hf.2.2.2.2
  refine ⟨hs.1, pairOpen_eq_punctured _ _ _ hs.1, ?_, ?_⟩
  · exact ⟨actualModularStageLeftChartValue p hp i Q f⟩
  · exact ⟨actualModularStageRightChartValue p hp i Q f⟩

end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStage_exists_native_charts

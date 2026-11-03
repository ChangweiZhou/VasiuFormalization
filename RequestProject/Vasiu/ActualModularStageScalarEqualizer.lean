import RequestProject.Vasiu.ActualModularStageRegularPair
import RequestProject.Reuse.RegularPairAwayEqualizer
import RequestProject.Reuse.LocalPairPuncturedCover

noncomputable section
namespace VasiuICM.StandardModularIntegralComponentBase
open ModularCurveLiteralSemantics IsLocalRing Polynomial
open StandardModularIntegralLevelThree StandardModularUniversalProjectiveCurve

/-- The actual produced parameter supplies both the genuine punctured cover and
its scalar localization equalizer, on the same finite-stage local ring. -/
theorem actualModularStage_exists_scalar_equalizer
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
      ((PrimeSpectrum.basicOpen (p : Localization.AtPrime Q) : Set (PrimeSpectrum (Localization.AtPrime Q))) ∪
        (PrimeSpectrum.basicOpen y : Set (PrimeSpectrum (Localization.AtPrime Q))) =
        {q : PrimeSpectrum (Localization.AtPrime Q) | q ≠ IsLocalRing.closedPoint (Localization.AtPrime Q)}) ∧
      (∀ (u : Localization.Away (p : Localization.AtPrime Q)) (v : Localization.Away y),
        IsLocalization.Away.awayToAwayRight (S := Localization.Away (p : Localization.AtPrime Q))
          (P := Localization.Away ((p : Localization.AtPrime Q) * y)) (p : Localization.AtPrime Q) y u =
        IsLocalization.Away.awayToAwayLeft (S := Localization.Away y)
          (P := Localization.Away ((p : Localization.AtPrime Q) * y)) y (p : Localization.AtPrime Q) v →
        ∃! r : Localization.AtPrime Q,
          algebraMap (Localization.AtPrime Q) (Localization.Away (p : Localization.AtPrime Q)) r = u ∧
          algebraMap (Localization.AtPrime Q) (Localization.Away y) r = v) := by
  have hdonor := actualModularStage_exists_regular_pair p hp h5 i Q hpQ hd
  rcases hdonor with ⟨f, hf⟩
  refine ⟨f, hf.1, ?_⟩
  dsimp only at hf ⊢
  have hs := hf.2.2.2.2
  refine ⟨hs.1, localPair_basicOpen_punctured _ _ hs.1, ?_⟩
  intro u v hcompat
  exact regularPair_away_equalizer _ _ hs.2.1 hs.2.2 u v hcompat

end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStage_exists_scalar_equalizer

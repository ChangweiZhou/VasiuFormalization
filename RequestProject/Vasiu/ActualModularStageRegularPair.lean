import RequestProject.Vasiu.ActualContractedPolynomialLocalRegularPair
import RequestProject.Vasiu.FiniteStageRegularPairTransfer
noncomputable section
namespace VasiuICM.StandardModularIntegralComponentBase
open ModularCurveLiteralSemantics IsLocalRing Polynomial
open StandardModularIntegralLevelThree StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p)
variable (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing))
variable (Q : Ideal (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing) i.val i.property).carrier) [Q.IsPrime]

include h5 in
theorem actualModularStage_exists_regular_pair
    (hpQ : (p : (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing) i.val i.property).carrier) ∈ Q)
    (hd : 2 ≤ ringKrullDim (Localization.AtPrime Q)) :
    ∃ f : ((basePrime p hp).localRing)[X], (coefficientParameterPrime ((basePrime p hp).localRing) (finiteStageCoefficientPrime ((basePrime p hp).localRing) i Q)) = Ideal.span {(p : ((basePrime p hp).localRing)[X]), f} ∧
      let yc := coefficientParameterLocalMap ((basePrime p hp).localRing) (finiteStageCoefficientPrime ((basePrime p hp).localRing) i Q) (algebraMap ((basePrime p hp).localRing)[X] (CoefficientParameterLocalRing ((basePrime p hp).localRing) (finiteStageCoefficientPrime ((basePrime p hp).localRing) i Q)) f)
      let yl := finiteStageCoefficientLocalMap ((basePrime p hp).localRing) i Q yc
      maximalIdeal (FiniteStageCoefficientLocalRing ((basePrime p hp).localRing) i Q) = Ideal.span {(p : (FiniteStageCoefficientLocalRing ((basePrime p hp).localRing) i Q)), yc} ∧
      IsSMulRegular (FiniteStageCoefficientLocalRing ((basePrime p hp).localRing) i Q) (p : (FiniteStageCoefficientLocalRing ((basePrime p hp).localRing) i Q)) ∧ IsSMulRegular (QuotSMulTop (p : (FiniteStageCoefficientLocalRing ((basePrime p hp).localRing) i Q)) (FiniteStageCoefficientLocalRing ((basePrime p hp).localRing) i Q)) yc ∧
      maximalIdeal (Localization.AtPrime Q) = Ideal.span {(p : (Localization.AtPrime Q)), yl} ∧
      IsSMulRegular (Localization.AtPrime Q) (p : (Localization.AtPrime Q)) ∧ IsSMulRegular (QuotSMulTop (p : (Localization.AtPrime Q)) (Localization.AtPrime Q)) yl := by
  have hdonor :=
    actualModularContractedPolynomialLocal_exists_regular_pair p hp h5 i Q hpQ hd
  rcases hdonor with ⟨f, hf⟩
  refine ⟨f, hf.1, ?_⟩
  exact finiteStage_regularPair_of_polynomialLocal (basePrime p hp).localRing i Q
    (modularBasePrime_three_isUnit p hp h5) p f hf.2.1 hf.2.2.1 hf.2.2.2
end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStage_exists_regular_pair

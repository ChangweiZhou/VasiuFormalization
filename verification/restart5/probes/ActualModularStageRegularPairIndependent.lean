import RequestProject.Vasiu.ActualModularStageRegularPair
noncomputable section
namespace VasiuICM.StandardModularIntegralComponentBase
open ModularCurveLiteralSemantics IsLocalRing Polynomial
open StandardModularIntegralLevelThree StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p)
variable (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing))
variable (Q : Ideal (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing) i.val i.property).carrier) [Q.IsPrime]

include h5 in
theorem actualModularStage_regular_pair_independent
    (hpQ : (p : (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing) i.val i.property).carrier) ∈ Q)
    (hd : 2 ≤ ringKrullDim (Localization.AtPrime Q)) :
    ∃ f : ((basePrime p hp).localRing)[X], (coefficientParameterPrime ((basePrime p hp).localRing) (finiteStageCoefficientPrime ((basePrime p hp).localRing) i Q)) = Ideal.span {(p : ((basePrime p hp).localRing)[X]), f} ∧
      let yc := coefficientParameterLocalMap ((basePrime p hp).localRing) (finiteStageCoefficientPrime ((basePrime p hp).localRing) i Q) (algebraMap ((basePrime p hp).localRing)[X] (CoefficientParameterLocalRing ((basePrime p hp).localRing) (finiteStageCoefficientPrime ((basePrime p hp).localRing) i Q)) f)
      let yl := finiteStageCoefficientLocalMap ((basePrime p hp).localRing) i Q yc
      maximalIdeal (FiniteStageCoefficientLocalRing ((basePrime p hp).localRing) i Q) = Ideal.span {(p : (FiniteStageCoefficientLocalRing ((basePrime p hp).localRing) i Q)), yc} ∧
      IsSMulRegular (FiniteStageCoefficientLocalRing ((basePrime p hp).localRing) i Q) (p : (FiniteStageCoefficientLocalRing ((basePrime p hp).localRing) i Q)) ∧ IsSMulRegular (QuotSMulTop (p : (FiniteStageCoefficientLocalRing ((basePrime p hp).localRing) i Q)) (FiniteStageCoefficientLocalRing ((basePrime p hp).localRing) i Q)) yc ∧
      maximalIdeal (Localization.AtPrime Q) = Ideal.span {(p : (Localization.AtPrime Q)), yl} ∧
      IsSMulRegular (Localization.AtPrime Q) (p : (Localization.AtPrime Q)) ∧ IsSMulRegular (QuotSMulTop (p : (Localization.AtPrime Q)) (Localization.AtPrime Q)) yl :=
  actualModularStage_exists_regular_pair p hp h5 i Q hpQ hd
end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStage_exists_regular_pair
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStage_regular_pair_independent

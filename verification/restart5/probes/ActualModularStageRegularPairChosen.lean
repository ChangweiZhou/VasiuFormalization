import RequestProject.Vasiu.ActualModularStageRegularPair
noncomputable section
namespace VasiuICM.StandardModularIntegralComponentBase
open ModularCurveLiteralSemantics IsLocalRing Polynomial
open StandardModularIntegralLevelThree StandardModularUniversalProjectiveCurve
private theorem chosen_prime_5 : Nat.Prime 5 := by decide
private theorem chosen_bound_5 : 5 ≤ 5 := by decide
section p5
variable (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime 5 chosen_prime_5).localRing))
variable (Q : Ideal (originalPrescribedDrinfeldAlgebra ((basePrime 5 chosen_prime_5).localRing) i.val i.property).carrier) [Q.IsPrime]

theorem actualModularStage_regular_pair_p5
    (hpQ : (5 : (originalPrescribedDrinfeldAlgebra ((basePrime 5 chosen_prime_5).localRing) i.val i.property).carrier) ∈ Q)
    (hd : 2 ≤ ringKrullDim (Localization.AtPrime Q)) :
    ∃ f : ((basePrime 5 chosen_prime_5).localRing)[X], (coefficientParameterPrime ((basePrime 5 chosen_prime_5).localRing) (finiteStageCoefficientPrime ((basePrime 5 chosen_prime_5).localRing) i Q)) = Ideal.span {(5 : ((basePrime 5 chosen_prime_5).localRing)[X]), f} ∧
      let yc := coefficientParameterLocalMap ((basePrime 5 chosen_prime_5).localRing) (finiteStageCoefficientPrime ((basePrime 5 chosen_prime_5).localRing) i Q) (algebraMap ((basePrime 5 chosen_prime_5).localRing)[X] (CoefficientParameterLocalRing ((basePrime 5 chosen_prime_5).localRing) (finiteStageCoefficientPrime ((basePrime 5 chosen_prime_5).localRing) i Q)) f)
      let yl := finiteStageCoefficientLocalMap ((basePrime 5 chosen_prime_5).localRing) i Q yc
      maximalIdeal (FiniteStageCoefficientLocalRing ((basePrime 5 chosen_prime_5).localRing) i Q) = Ideal.span {(5 : (FiniteStageCoefficientLocalRing ((basePrime 5 chosen_prime_5).localRing) i Q)), yc} ∧
      IsSMulRegular (FiniteStageCoefficientLocalRing ((basePrime 5 chosen_prime_5).localRing) i Q) (5 : (FiniteStageCoefficientLocalRing ((basePrime 5 chosen_prime_5).localRing) i Q)) ∧ IsSMulRegular (QuotSMulTop (5 : (FiniteStageCoefficientLocalRing ((basePrime 5 chosen_prime_5).localRing) i Q)) (FiniteStageCoefficientLocalRing ((basePrime 5 chosen_prime_5).localRing) i Q)) yc ∧
      maximalIdeal (Localization.AtPrime Q) = Ideal.span {(5 : (Localization.AtPrime Q)), yl} ∧
      IsSMulRegular (Localization.AtPrime Q) (5 : (Localization.AtPrime Q)) ∧ IsSMulRegular (QuotSMulTop (5 : (Localization.AtPrime Q)) (Localization.AtPrime Q)) yl :=
  actualModularStage_exists_regular_pair 5 chosen_prime_5 chosen_bound_5 i Q hpQ hd
end p5
private theorem chosen_prime_7 : Nat.Prime 7 := by decide
private theorem chosen_bound_7 : 5 ≤ 7 := by decide
section p7
variable (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime 7 chosen_prime_7).localRing))
variable (Q : Ideal (originalPrescribedDrinfeldAlgebra ((basePrime 7 chosen_prime_7).localRing) i.val i.property).carrier) [Q.IsPrime]

theorem actualModularStage_regular_pair_p7
    (hpQ : (7 : (originalPrescribedDrinfeldAlgebra ((basePrime 7 chosen_prime_7).localRing) i.val i.property).carrier) ∈ Q)
    (hd : 2 ≤ ringKrullDim (Localization.AtPrime Q)) :
    ∃ f : ((basePrime 7 chosen_prime_7).localRing)[X], (coefficientParameterPrime ((basePrime 7 chosen_prime_7).localRing) (finiteStageCoefficientPrime ((basePrime 7 chosen_prime_7).localRing) i Q)) = Ideal.span {(7 : ((basePrime 7 chosen_prime_7).localRing)[X]), f} ∧
      let yc := coefficientParameterLocalMap ((basePrime 7 chosen_prime_7).localRing) (finiteStageCoefficientPrime ((basePrime 7 chosen_prime_7).localRing) i Q) (algebraMap ((basePrime 7 chosen_prime_7).localRing)[X] (CoefficientParameterLocalRing ((basePrime 7 chosen_prime_7).localRing) (finiteStageCoefficientPrime ((basePrime 7 chosen_prime_7).localRing) i Q)) f)
      let yl := finiteStageCoefficientLocalMap ((basePrime 7 chosen_prime_7).localRing) i Q yc
      maximalIdeal (FiniteStageCoefficientLocalRing ((basePrime 7 chosen_prime_7).localRing) i Q) = Ideal.span {(7 : (FiniteStageCoefficientLocalRing ((basePrime 7 chosen_prime_7).localRing) i Q)), yc} ∧
      IsSMulRegular (FiniteStageCoefficientLocalRing ((basePrime 7 chosen_prime_7).localRing) i Q) (7 : (FiniteStageCoefficientLocalRing ((basePrime 7 chosen_prime_7).localRing) i Q)) ∧ IsSMulRegular (QuotSMulTop (7 : (FiniteStageCoefficientLocalRing ((basePrime 7 chosen_prime_7).localRing) i Q)) (FiniteStageCoefficientLocalRing ((basePrime 7 chosen_prime_7).localRing) i Q)) yc ∧
      maximalIdeal (Localization.AtPrime Q) = Ideal.span {(7 : (Localization.AtPrime Q)), yl} ∧
      IsSMulRegular (Localization.AtPrime Q) (7 : (Localization.AtPrime Q)) ∧ IsSMulRegular (QuotSMulTop (7 : (Localization.AtPrime Q)) (Localization.AtPrime Q)) yl :=
  actualModularStage_exists_regular_pair 7 chosen_prime_7 chosen_bound_7 i Q hpQ hd
end p7
end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStage_regular_pair_p5
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStage_regular_pair_p7

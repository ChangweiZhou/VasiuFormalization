import RequestProject.Vasiu.ActualContractedPolynomialLocalRegularPair
noncomputable section
set_option autoImplicit false
namespace VasiuICM.StandardModularIntegralComponentBase
open StandardModularUniversalProjectiveCurve StandardModularIntegralLevelThree
open ModularCurveLiteralSemantics IsLocalRing Polynomial
theorem actualContractedPolynomialLocal_independent :
∀ (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p)
 (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing))
 (Q : Ideal (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing) i.val i.property).carrier) [Q.IsPrime]
 (hpQ : (p : (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing) i.val i.property).carrier) ∈ Q)
 (hd : 2 ≤ ringKrullDim (Localization.AtPrime Q)),
 ∃ f : Polynomial ((basePrime p hp).localRing),
 (coefficientParameterPrime ((basePrime p hp).localRing) (finiteStageCoefficientPrime ((basePrime p hp).localRing) i Q)) = Ideal.span {(p : Polynomial ((basePrime p hp).localRing)), f} ∧
 maximalIdeal (Localization.AtPrime (coefficientParameterPrime ((basePrime p hp).localRing) (finiteStageCoefficientPrime ((basePrime p hp).localRing) i Q))) = Ideal.span {(p : (Localization.AtPrime (coefficientParameterPrime ((basePrime p hp).localRing) (finiteStageCoefficientPrime ((basePrime p hp).localRing) i Q)))), algebraMap (Polynomial ((basePrime p hp).localRing)) (Localization.AtPrime (coefficientParameterPrime ((basePrime p hp).localRing) (finiteStageCoefficientPrime ((basePrime p hp).localRing) i Q))) f} ∧
 IsSMulRegular (Localization.AtPrime (coefficientParameterPrime ((basePrime p hp).localRing) (finiteStageCoefficientPrime ((basePrime p hp).localRing) i Q))) (p : (Localization.AtPrime (coefficientParameterPrime ((basePrime p hp).localRing) (finiteStageCoefficientPrime ((basePrime p hp).localRing) i Q)))) ∧
 IsSMulRegular (QuotSMulTop (p : (Localization.AtPrime (coefficientParameterPrime ((basePrime p hp).localRing) (finiteStageCoefficientPrime ((basePrime p hp).localRing) i Q)))) (Localization.AtPrime (coefficientParameterPrime ((basePrime p hp).localRing) (finiteStageCoefficientPrime ((basePrime p hp).localRing) i Q)))) (algebraMap (Polynomial ((basePrime p hp).localRing)) (Localization.AtPrime (coefficientParameterPrime ((basePrime p hp).localRing) (finiteStageCoefficientPrime ((basePrime p hp).localRing) i Q))) f) :=
  actualModularContractedPolynomialLocal_exists_regular_pair
end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularContractedPolynomialLocal_exists_regular_pair
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualContractedPolynomialLocal_independent

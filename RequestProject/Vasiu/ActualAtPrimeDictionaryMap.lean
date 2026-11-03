import RequestProject.Vasiu.ActualAtPrimeDictionaryCarrier
noncomputable section
namespace VasiuICM.StandardModularIntegralComponentBase
open ModularCurveLiteralSemantics StandardModularIntegralLevelThree StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime)
variable (i : ThreeDivisibleUnitDrinfeldLevel (basePrime p hp).localRing)
variable (Q : Ideal (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier) [Q.IsPrime]

theorem actual_atPrime_dictionary_algebraMap :
    HEq (letI := actualPolynomialExpectedRing p hp; letI := coefficientParameterPrime_isPrime (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q); algebraMap (actualPolynomialExpected p hp) (Localization.AtPrime (actualContractedPrimeExpected p hp i Q)))
      (letI := actualPolynomialDirectRing p hp; letI := coefficientParameterPrime_isPrime (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q); algebraMap (actualPolynomialDirect p hp) (Localization.AtPrime (actualContractedPrimeDirect p hp i Q))) :=
  atPrime_dictionary_algebraMap (actualPolynomialExpectedRing p hp) (actualPolynomialDirectRing p hp)
    (actualContractedPrimeExpected p hp i Q) (actualContractedPrimeDirect p hp i Q)
    (coefficientParameterPrime_isPrime _ _) (coefficientParameterPrime_isPrime _ _)
    (localization_polynomial_commRing_carrier
      (NumberField.RingOfIntegers ModularCurveShimura.adjointReflexField.field)
      (basePrime p hp).prime.primeCompl)
    (actualPolynomial_commRing_dictionary_heq p hp) (HEq.rfl)
end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actual_atPrime_dictionary_algebraMap

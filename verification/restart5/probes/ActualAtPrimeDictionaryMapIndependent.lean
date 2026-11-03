import RequestProject.Vasiu.ActualAtPrimeDictionaryMap
noncomputable section
namespace VasiuICM.StandardModularIntegralComponentBase
open ModularCurveLiteralSemantics StandardModularIntegralLevelThree StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime)
variable (i : ThreeDivisibleUnitDrinfeldLevel (basePrime p hp).localRing)
variable (Q : Ideal (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier) [Q.IsPrime]

example :
    HEq (letI := actualPolynomialExpectedRing p hp; letI := coefficientParameterPrime_isPrime (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q); algebraMap (actualPolynomialExpected p hp) (Localization.AtPrime (actualContractedPrimeExpected p hp i Q)))
      (letI := actualPolynomialDirectRing p hp; letI := coefficientParameterPrime_isPrime (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q); algebraMap (actualPolynomialDirect p hp) (Localization.AtPrime (actualContractedPrimeDirect p hp i Q))) := actual_atPrime_dictionary_algebraMap p hp i Q
end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actual_atPrime_dictionary_algebraMap

import RequestProject.Vasiu.ActualAtPrimeDictionaryMapApply
noncomputable section
namespace VasiuICM.StandardModularIntegralComponentBase
open ModularCurveLiteralSemantics StandardModularIntegralLevelThree StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime)
variable (i : ThreeDivisibleUnitDrinfeldLevel (basePrime p hp).localRing)
variable (Q : Ideal (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier) [Q.IsPrime]

example (f : actualPolynomialExpected p hp) :
    HEq (letI := actualPolynomialExpectedRing p hp; letI := coefficientParameterPrime_isPrime (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q); algebraMap (actualPolynomialExpected p hp) (Localization.AtPrime (actualContractedPrimeExpected p hp i Q)) f)
      (letI := actualPolynomialDirectRing p hp; letI := coefficientParameterPrime_isPrime (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q); algebraMap (actualPolynomialDirect p hp) (Localization.AtPrime (actualContractedPrimeDirect p hp i Q)) f) := actual_atPrime_dictionary_algebraMap_apply p hp i Q f
end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actual_atPrime_dictionary_algebraMap_apply

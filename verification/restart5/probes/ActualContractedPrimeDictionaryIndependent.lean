import RequestProject.Vasiu.ActualContractedPrimeDictionary
noncomputable section
namespace VasiuICM.StandardModularIntegralComponentBase
open ModularCurveLiteralSemantics StandardModularIntegralLevelThree StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime)
variable (i : ThreeDivisibleUnitDrinfeldLevel (basePrime p hp).localRing)
variable (Q : Ideal (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier) [Q.IsPrime]

example :
    HEq (polynomialPrimeDictionaryTransport (basePrime p hp).localRing
      (actualBase_semiring_dictionary_eq p hp) (actualContractedPrimeDictionary p hp i Q)).1
      (coefficientParameterPrime (basePrime p hp).localRing
        (finiteStageCoefficientPrime (basePrime p hp).localRing i Q)) := actualContractedPrimeDictionary_ideal p hp i Q
example :
    HEq (polynomialPrimeDictionaryComplement (basePrime p hp).localRing
      (actualBaseDirectSemiring p hp)
      (polynomialPrimeDictionaryTransport (basePrime p hp).localRing
        (actualBase_semiring_dictionary_eq p hp) (actualContractedPrimeDictionary p hp i Q)))
      (coefficientParameterPrime (basePrime p hp).localRing
        (finiteStageCoefficientPrime (basePrime p hp).localRing i Q)).primeCompl := actualContractedPrimeDictionary_primeCompl p hp i Q
end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualBase_semiring_dictionary_eq
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualContractedPrimeDictionary
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualContractedPrimeDictionary_ideal
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualContractedPrimeDictionary_primeCompl

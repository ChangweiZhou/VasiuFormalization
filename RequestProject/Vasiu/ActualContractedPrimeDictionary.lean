import RequestProject.Vasiu.ActualModularStageContractedHeight
import RequestProject.Reuse.PolynomialSemiringCoherence
import RequestProject.Reuse.PolynomialPrimeDictionaryTransport
noncomputable section
namespace VasiuICM.StandardModularIntegralComponentBase
open ModularCurveLiteralSemantics StandardModularIntegralLevelThree
open StandardModularUniversalProjectiveCurve

abbrev actualBaseProjectedSemiring (p : ℕ) (hp : p.Prime) : Semiring (basePrime p hp).localRing :=
  (OreLocalization.instCommRing
    (R := NumberField.RingOfIntegers ModularCurveShimura.adjointReflexField.field)
    (S := (basePrime p hp).prime.primeCompl)).toCommSemiring.toSemiring
abbrev actualBaseDirectSemiring (p : ℕ) (hp : p.Prime) : Semiring (basePrime p hp).localRing :=
  OreLocalization.instSemiring
    (R := NumberField.RingOfIntegers ModularCurveShimura.adjointReflexField.field)
    (S := (basePrime p hp).prime.primeCompl)

theorem actualBase_semiring_dictionary_eq (p : ℕ) (hp : p.Prime) :
    actualBaseProjectedSemiring p hp = actualBaseDirectSemiring p hp :=
  localization_commRing_toSemiring
    (NumberField.RingOfIntegers ModularCurveShimura.adjointReflexField.field)
    (basePrime p hp).prime.primeCompl

variable (p : ℕ) (hp : p.Prime)
variable (i : ThreeDivisibleUnitDrinfeldLevel (basePrime p hp).localRing)
variable (Q : Ideal (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier) [Q.IsPrime]

/-- The actual contracted prime with its existing primality proof, not a new prime. -/
def actualContractedPrimeDictionary :
    PolynomialPrimeDictionary (basePrime p hp).localRing (actualBaseProjectedSemiring p hp) :=
  ⟨coefficientParameterPrime (basePrime p hp).localRing
    (finiteStageCoefficientPrime (basePrime p hp).localRing i Q), inferInstance⟩

theorem actualContractedPrimeDictionary_ideal :
    HEq (polynomialPrimeDictionaryTransport (basePrime p hp).localRing
      (actualBase_semiring_dictionary_eq p hp) (actualContractedPrimeDictionary p hp i Q)).1
      (coefficientParameterPrime (basePrime p hp).localRing
        (finiteStageCoefficientPrime (basePrime p hp).localRing i Q)) :=
  polynomialPrimeDictionaryTransport_ideal (basePrime p hp).localRing
    (actualBase_semiring_dictionary_eq p hp) (actualContractedPrimeDictionary p hp i Q)

theorem actualContractedPrimeDictionary_primeCompl :
    HEq (polynomialPrimeDictionaryComplement (basePrime p hp).localRing
      (actualBaseDirectSemiring p hp)
      (polynomialPrimeDictionaryTransport (basePrime p hp).localRing
        (actualBase_semiring_dictionary_eq p hp) (actualContractedPrimeDictionary p hp i Q)))
      (coefficientParameterPrime (basePrime p hp).localRing
        (finiteStageCoefficientPrime (basePrime p hp).localRing i Q)).primeCompl :=
  polynomialPrimeDictionaryTransport_primeCompl (basePrime p hp).localRing
    (actualBase_semiring_dictionary_eq p hp) (actualContractedPrimeDictionary p hp i Q)
end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualBase_semiring_dictionary_eq
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualContractedPrimeDictionary_ideal
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualContractedPrimeDictionary_primeCompl

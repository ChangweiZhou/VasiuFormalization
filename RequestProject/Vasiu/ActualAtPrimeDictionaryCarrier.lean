import RequestProject.Vasiu.ActualPolynomialRingDictionary
import RequestProject.Reuse.AtPrimeDictionaryCongruence
noncomputable section
namespace VasiuICM.StandardModularIntegralComponentBase
open ModularCurveLiteralSemantics StandardModularIntegralLevelThree StandardModularUniversalProjectiveCurve

abbrev actualPolynomialExpected (p : ℕ) (hp : p.Prime) :=
  @Polynomial (basePrime p hp).localRing (actualBaseProjectedSemiring p hp)
abbrev actualPolynomialDirect (p : ℕ) (hp : p.Prime) :=
  @Polynomial (basePrime p hp).localRing (actualBaseDirectSemiring p hp)
abbrev actualPolynomialExpectedRing (p : ℕ) (hp : p.Prime) : CommRing (actualPolynomialExpected p hp) :=
  @AddMonoidAlgebra.commRing (basePrime p hp).localRing ℕ
    (OreLocalization.instCommRing
      (R := NumberField.RingOfIntegers ModularCurveShimura.adjointReflexField.field)
      (S := (basePrime p hp).prime.primeCompl)) _
abbrev actualPolynomialDirectRing (p : ℕ) (hp : p.Prime) : CommRing (actualPolynomialDirect p hp) :=
  @AddMonoidAlgebra.commRing (basePrime p hp).localRing ℕ
    (OreLocalization.instCommRing
      (R := NumberField.RingOfIntegers ModularCurveShimura.adjointReflexField.field)
      (S := (basePrime p hp).prime.primeCompl)) _

variable (p : ℕ) (hp : p.Prime)
variable (i : ThreeDivisibleUnitDrinfeldLevel (basePrime p hp).localRing)
variable (Q : Ideal (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier) [Q.IsPrime]

abbrev actualContractedPrimeExpected :
    @Ideal (actualPolynomialExpected p hp) (actualPolynomialExpectedRing p hp).toCommSemiring.toSemiring :=
  coefficientParameterPrime (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q)
abbrev actualContractedPrimeDirect :
    @Ideal (actualPolynomialDirect p hp) (actualPolynomialDirectRing p hp).toCommSemiring.toSemiring :=
  coefficientParameterPrime (basePrime p hp).localRing (finiteStageCoefficientPrime (basePrime p hp).localRing i Q)

abbrev actualAtPrimeExpected :=
  @Localization.AtPrime (actualPolynomialExpected p hp) (actualPolynomialExpectedRing p hp).toCommSemiring
    (actualContractedPrimeExpected p hp i Q) (coefficientParameterPrime_isPrime _ _)
abbrev actualAtPrimeDirect :=
  @Localization.AtPrime (actualPolynomialDirect p hp) (actualPolynomialDirectRing p hp).toCommSemiring
    (actualContractedPrimeDirect p hp i Q) (coefficientParameterPrime_isPrime _ _)

theorem actual_atPrime_dictionary_carrier :
    actualAtPrimeExpected p hp i Q = actualAtPrimeDirect p hp i Q :=
  atPrime_dictionary_carrier (actualPolynomialExpectedRing p hp) (actualPolynomialDirectRing p hp)
    (actualContractedPrimeExpected p hp i Q) (actualContractedPrimeDirect p hp i Q)
    (coefficientParameterPrime_isPrime _ _) (coefficientParameterPrime_isPrime _ _)
    (localization_polynomial_commRing_carrier
      (NumberField.RingOfIntegers ModularCurveShimura.adjointReflexField.field)
      (basePrime p hp).prime.primeCompl)
    (actualPolynomial_commRing_dictionary_heq p hp) (HEq.rfl)
end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actual_atPrime_dictionary_carrier

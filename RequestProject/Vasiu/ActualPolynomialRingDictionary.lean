import RequestProject.Vasiu.ActualContractedPrimeDictionary
import RequestProject.Reuse.LocalizationPolynomialRingHEq
noncomputable section
namespace VasiuICM.StandardModularIntegralComponentBase
open ModularCurveLiteralSemantics

theorem actualPolynomial_commRing_dictionary_heq (p : ℕ) (hp : p.Prime) :
    HEq
      (show CommRing (@Polynomial (basePrime p hp).localRing (actualBaseProjectedSemiring p hp)) from
        @Polynomial.commRing (basePrime p hp).localRing
          (OreLocalization.instCommRing
            (R := NumberField.RingOfIntegers ModularCurveShimura.adjointReflexField.field)
            (S := (basePrime p hp).prime.primeCompl)))
      (show CommRing (@Polynomial (basePrime p hp).localRing (actualBaseDirectSemiring p hp)) from
        @Polynomial.commRing (basePrime p hp).localRing
          (OreLocalization.instCommRing
            (R := NumberField.RingOfIntegers ModularCurveShimura.adjointReflexField.field)
            (S := (basePrime p hp).prime.primeCompl))) :=
  localization_polynomial_commRing_heq
    (NumberField.RingOfIntegers ModularCurveShimura.adjointReflexField.field)
    (basePrime p hp).prime.primeCompl
end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualPolynomial_commRing_dictionary_heq

import RequestProject.Vasiu.ActualContractedPrimeDictionary
import RequestProject.Reuse.LocalizationPolynomialRingHEq
noncomputable section
namespace VasiuICM.StandardModularIntegralComponentBase
open ModularCurveLiteralSemantics

theorem actualPolynomial_commRing_dictionary_heq (p : ℕ) (hp : p.Prime) :
    HEq
      (show CommRing (@Polynomial (basePrime p hp).localRing (actualBaseProjectedSemiring p hp)) from
        @AddMonoidAlgebra.commRing (basePrime p hp).localRing ℕ
          (OreLocalization.instCommRing
            (R := NumberField.RingOfIntegers ModularCurveShimura.adjointReflexField.field)
            (S := (basePrime p hp).prime.primeCompl)) _)
      (show CommRing (@Polynomial (basePrime p hp).localRing (actualBaseDirectSemiring p hp)) from
        @AddMonoidAlgebra.commRing (basePrime p hp).localRing ℕ
          (OreLocalization.instCommRing
            (R := NumberField.RingOfIntegers ModularCurveShimura.adjointReflexField.field)
            (S := (basePrime p hp).prime.primeCompl)) _) :=
  localization_polynomial_commRing_heq
    (NumberField.RingOfIntegers ModularCurveShimura.adjointReflexField.field)
    (basePrime p hp).prime.primeCompl
end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualPolynomial_commRing_dictionary_heq

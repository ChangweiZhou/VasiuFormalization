import RequestProject.Vasiu.OriginalCoefficientEtaleChart

noncomputable section
namespace VasiuICM.StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]

/-- Etaleness over the actual polynomial parameter C, on the original ring. -/
theorem originalCoordinateRing_polynomialEtale (h3 : IsUnit (3 : R)) :
    Algebra.Etale (Polynomial R) (CoordinateRing R) :=
  Algebra.Etale.of_equiv (originalCoefficientEtaleChartEquiv R h3)

end VasiuICM.StandardModularIntegralLevelThree
#print axioms VasiuICM.StandardModularIntegralLevelThree.originalCoordinateRing_polynomialEtale

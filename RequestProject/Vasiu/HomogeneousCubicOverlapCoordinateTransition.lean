import RequestProject.Vasiu.HomogeneousCubicOverlapQuotient
import RequestProject.Vasiu.HomogeneousCubicChartCoordinateReadback
import RequestProject.Vasiu.PolynomialCoordinateOverlapRatios

/-! Actual normalized coordinate transition in the same quotient overlap.
The transition factor is a unit even over nonreduced coefficient rings. -/
noncomputable section
universe u
open HomogeneousLocalization
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type u} [CommRing R]
  (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3) (i j k : Fin 3)

theorem homogeneousCubicOverlapCoordinate_isUnit :
    IsUnit (homogeneousCubicOverlapQuotientLeft F hF i j
      (homogeneousCubicChartCoordinate F hF i j)) := by
  exact (polynomialCoordinateOverlapRatio_isUnit (R := R) i j).map
    (Ideal.Quotient.mk (homogeneousCubicOverlapIdeal F hF i j))

theorem homogeneousCubicOverlapCoordinate_transition :
    homogeneousCubicOverlapQuotientLeft F hF i j
      (homogeneousCubicChartCoordinate F hF i k) =
    homogeneousCubicOverlapQuotientLeft F hF i j
      (homogeneousCubicChartCoordinate F hF i j) *
    homogeneousCubicOverlapQuotientRight F hF i j
      (homogeneousCubicChartCoordinate F hF j k) := by
  have h := congrArg (Ideal.Quotient.mk (homogeneousCubicOverlapIdeal F hF i j))
    (polynomialCoordinateOverlapRatio_transition (R := R) i j k)
  simpa only [map_mul] using! h

end VasiuICM
#print axioms VasiuICM.homogeneousCubicOverlapCoordinate_isUnit
#print axioms VasiuICM.homogeneousCubicOverlapCoordinate_transition

import RequestProject.Vasiu.HomogeneousCubicOverlapQuotient
import RequestProject.Vasiu.HomogeneousCubicChartEquation
noncomputable section
universe u
open HomogeneousLocalization
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra

theorem homogeneousCubicOverlapQuotient_constants
    {R : Type u} [CommRing R] (F : MvPolynomial (Fin 3) R)
    (hF : F.IsHomogeneous 3) (i j : Fin 3) (r : R) :
    homogeneousCubicOverlapQuotientLeft F hF i j
      (homogeneousCubicChartConstants F hF i r) =
    homogeneousCubicOverlapQuotientRight F hF i j
      (homogeneousCubicChartConstants F hF j r) := by
  change Ideal.Quotient.mk (homogeneousCubicOverlapIdeal F hF i j)
      (homogeneousCoordinateOverlapLeft (R := R) i j (homogeneousCoordinateAwayConstants (R := R) i r)) =
    Ideal.Quotient.mk (homogeneousCubicOverlapIdeal F hF i j)
      (homogeneousCoordinateOverlapRight (R := R) i j (homogeneousCoordinateAwayConstants (R := R) j r))
  congr 1
  simp only [homogeneousCoordinateOverlapLeft,homogeneousCoordinateOverlapRight,
    homogeneousCoordinateAwayConstants,RingHom.comp_apply,awayMap_fromZeroRingHom]

end VasiuICM
#print axioms VasiuICM.homogeneousCubicOverlapQuotient_constants

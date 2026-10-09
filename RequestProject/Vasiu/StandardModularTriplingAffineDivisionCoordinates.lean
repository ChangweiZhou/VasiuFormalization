import RequestProject.Vasiu.StandardModularTriplingAffineDivision

/-! # Coordinates of the actual rational division-algebra equivalence

The bivariate quotient equivalence retains the literal X and Y coordinates.
These formulas identify its eight section restrictions with the existing
universal level-three sections.
-/

noncomputable section
namespace VasiuICM.StandardModularTriplingAffineDivision

open WeierstrassCubic WeierstrassCubic.Tripling
open StandardModularFineLevelThreeScheme

local notation "A₃" => StandardModularFineLevelThreeScheme.CoordinateRing

theorem affineDivisionEquiv_polynomial (p : AffinePolynomialRing (A := A₃)) :
    affineDivisionEquiv (affineDivisionMap a1 a3 (affineQuotientMap rationalCurve p)) =
      Ideal.Quotient.mk universalTorsionData.torsionIdeal
        (Polynomial.Bivariate.equivMvPolynomial A₃ p) := by
  rfl

@[simp] theorem affineDivisionEquiv_X :
    affineDivisionEquiv (affineDivisionMap a1 a3 (affineX rationalCurve)) =
      universalTorsionData.xgen := by
  change affineDivisionEquiv (affineDivisionMap a1 a3
    (affineQuotientMap rationalCurve (Polynomial.C Polynomial.X))) = _
  rw [affineDivisionEquiv_polynomial, Polynomial.Bivariate.equivMvPolynomial_C_X]
  rfl

@[simp] theorem affineDivisionEquiv_Y :
    affineDivisionEquiv (affineDivisionMap a1 a3 (affineY rationalCurve)) =
      universalTorsionData.ygen := by
  change affineDivisionEquiv (affineDivisionMap a1 a3
    (affineQuotientMap rationalCurve Polynomial.X)) = _
  rw [affineDivisionEquiv_polynomial, Polynomial.Bivariate.equivMvPolynomial_X]
  rfl

@[simp] theorem affineDivisionEquiv_base (a : A₃) :
    affineDivisionEquiv (affineDivisionMap a1 a3
      (algebraMap A₃ (AffineCoordinateRing rationalCurve) a)) =
      algebraMap A₃ affineThreeTorsionAlgebra a := by
  exact affineDivisionEquiv.commutes a

end VasiuICM.StandardModularTriplingAffineDivision

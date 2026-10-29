import RequestProject.Vasiu.IntegralTriplingAffineDivision

/-! Literal polynomial and coordinate readbacks of the integral division
quotient comparison. These supply actual section embeddings, not field points. -/
noncomputable section
namespace VasiuICM.StandardModularIntegralLevelThree.IntegralTriplingAffineDivision
open WeierstrassCubic WeierstrassCubic.Tripling IntegralTorsionSections
variable (R : Type) [CommRing R]
local notation "A₀" => CoordinateRing R
local notation "a1" => a1Coord R
local notation "a3" => a3Coord R

theorem affineDivisionEquiv_polynomial (p : AffinePolynomialRing (A := A₀)) :
    affineDivisionEquiv R (affineDivisionMap a1 a3
      (affineQuotientMap (integralCurve R) p)) =
    Ideal.Quotient.mk (universalTorsionData R).torsionIdeal
      (Polynomial.Bivariate.equivMvPolynomial A₀ p) := by
  rfl

theorem affineDivisionEquiv_x :
    affineDivisionEquiv R (affineDivisionMap a1 a3 (affineX (integralCurve R))) =
      (universalTorsionData R).xgen := by
  rw [affineX, affineDivisionEquiv_polynomial,
    Polynomial.Bivariate.equivMvPolynomial_C_X]
  rfl

theorem affineDivisionEquiv_y :
    affineDivisionEquiv R (affineDivisionMap a1 a3 (affineY (integralCurve R))) =
      (universalTorsionData R).ygen := by
  rw [affineY, affineDivisionEquiv_polynomial,
    Polynomial.Bivariate.equivMvPolynomial_X]
  rfl

theorem affineDivisionEquiv_eval_x (i : Fin 4 × Bool) :
    (universalTorsionData R).evalPt i
      (affineDivisionEquiv R (affineDivisionMap a1 a3 (affineX (integralCurve R)))) =
    xCoordinates R i.1 := by
  rw [affineDivisionEquiv_x, ThreeTorsionSplitAlgebra.TorsionData.evalPt_xgen]
  rfl

theorem affineDivisionEquiv_eval_y (i : Fin 4 × Bool) :
    (universalTorsionData R).evalPt i
      (affineDivisionEquiv R (affineDivisionMap a1 a3 (affineY (integralCurve R)))) =
    yCoordinates R i.1 i.2 := by
  rw [affineDivisionEquiv_y, ThreeTorsionSplitAlgebra.TorsionData.evalPt_ygen]
  rfl

end VasiuICM.StandardModularIntegralLevelThree.IntegralTriplingAffineDivision
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTriplingAffineDivision.affineDivisionEquiv_polynomial
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTriplingAffineDivision.affineDivisionEquiv_eval_x
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTriplingAffineDivision.affineDivisionEquiv_eval_y

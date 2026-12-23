import RequestProject.Vasiu.HomogeneousChartZeroPolynomialEquiv
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

/-! The literal quotient chart zero of the SAME filtered homogeneous cubic
is the native Weierstrass coordinate ring. Signs and both generators are explicit. -/
noncomputable section
universe u
open HomogeneousLocalization Polynomial
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type u} [CommRing R]

/-- Our filtered equation has negative xy and y coefficients. -/
def filteredAffineWeierstrassCurve (a1 a2 a3 a4 a6 : R) : WeierstrassCurve.Affine R where
  a₁ := -a1
  a₂ := a2
  a₃ := -a3
  a₄ := a4
  a₆ := a6

theorem chartZeroPolynomialEquiv_filteredCubicElement (a1 a2 a3 a4 a6 : R) :
    homogeneousChartZeroPolynomialEquiv (R := R)
      (homogeneousCubicChartElement (filteredWeierstrassCubic a1 a2 a3 a4 a6)
        (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) 0) =
      (filteredAffineWeierstrassCurve a1 a2 a3 a4 a6).polynomial := by
  change chartZeroAwayToPolynomial (R := R) (Away.mk _ _ 3 _ _) = _
  rw [chartZeroAwayToPolynomial_mk]
  simp only [filteredWeierstrassCubic,filteredAffineWeierstrassCurve,
    WeierstrassCurve.Affine.polynomial,map_sub,map_mul,map_pow,map_add,map_neg,map_one,
    MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_C,RingHom.comp_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, Matrix.cons_val_one,one_pow,mul_one,one_mul]
  ring

/-- No independent model is assumed: the quotient equivalence is induced
by the explicit zero-chart dehomogenization map and the exact ideal image. -/
def filteredCubicChartZeroEquivCoordinateRing (a1 a2 a3 a4 a6 : R) :
    HomogeneousCubicChartRing (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) 0 ≃+*
      (filteredAffineWeierstrassCurve a1 a2 a3 a4 a6).CoordinateRing :=
  Ideal.quotientEquiv
    (homogeneousCubicChartIdeal (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) 0)
    (Ideal.span {(filteredAffineWeierstrassCurve a1 a2 a3 a4 a6).polynomial})
    (homogeneousChartZeroPolynomialEquiv (R := R)) (by
      rw [homogeneousCubicChartIdeal,Ideal.map_span,Set.image_singleton]
      exact congrArg (fun z : R[X][X] => Ideal.span {z})
        (chartZeroPolynomialEquiv_filteredCubicElement a1 a2 a3 a4 a6).symm)

/-- Exact x-coordinate, not an unspecified generator of an isomorphic ring. -/
theorem filteredCubicChartZeroEquivCoordinateRing_x (a1 a2 a3 a4 a6 : R) :
    filteredCubicChartZeroEquivCoordinateRing a1 a2 a3 a4 a6
      (homogeneousCubicChartCoordinate (filteredWeierstrassCubic a1 a2 a3 a4 a6)
        (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) 0 1) =
      WeierstrassCurve.Affine.CoordinateRing.mk
        (filteredAffineWeierstrassCurve a1 a2 a3 a4 a6) (Polynomial.C Polynomial.X) := by
  change Ideal.quotientEquiv _ _ _ _
    (Ideal.Quotient.mk _ (homogeneousCoordinateAwayRatio (R := R) 0 1)) = _
  rw [Ideal.quotientEquiv_mk]
  change Ideal.Quotient.mk _ (chartZeroAwayToPolynomial (R := R)
    (homogeneousCoordinateAwayRatio (R := R) 0 1)) = _
  rw [chartZeroAwayToPolynomial_ratio]
  rfl

theorem filteredCubicChartZeroEquivCoordinateRing_y (a1 a2 a3 a4 a6 : R) :
    filteredCubicChartZeroEquivCoordinateRing a1 a2 a3 a4 a6
      (homogeneousCubicChartCoordinate (filteredWeierstrassCubic a1 a2 a3 a4 a6)
        (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) 0 2) =
      WeierstrassCurve.Affine.CoordinateRing.mk
        (filteredAffineWeierstrassCurve a1 a2 a3 a4 a6) Polynomial.X := by
  change Ideal.quotientEquiv _ _ _ _
    (Ideal.Quotient.mk _ (homogeneousCoordinateAwayRatio (R := R) 0 2)) = _
  rw [Ideal.quotientEquiv_mk]
  change Ideal.Quotient.mk _ (chartZeroAwayToPolynomial (R := R)
    (homogeneousCoordinateAwayRatio (R := R) 0 2)) = _
  rw [chartZeroAwayToPolynomial_ratio]
  rfl

theorem filteredCubicChartZeroEquivCoordinateRing_constant (a1 a2 a3 a4 a6 r : R) :
    filteredCubicChartZeroEquivCoordinateRing a1 a2 a3 a4 a6
      (homogeneousCubicChartConstants (filteredWeierstrassCubic a1 a2 a3 a4 a6)
        (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) 0 r) =
      WeierstrassCurve.Affine.CoordinateRing.mk
        (filteredAffineWeierstrassCurve a1 a2 a3 a4 a6) (Polynomial.C (Polynomial.C r)) := by
  change Ideal.quotientEquiv _ _ _ _
    (Ideal.Quotient.mk _ (homogeneousCoordinateAwayConstants (R := R) 0 r)) = _
  rw [Ideal.quotientEquiv_mk]
  change Ideal.Quotient.mk _ (chartZeroAwayToPolynomial (R := R)
    (homogeneousCoordinateAwayConstants (R := R) 0 r)) = _
  rw [chartZeroAwayToPolynomial_constant]
  rfl

end VasiuICM
#print axioms VasiuICM.filteredCubicChartZeroEquivCoordinateRing
#print axioms VasiuICM.filteredCubicChartZeroEquivCoordinateRing_x
#print axioms VasiuICM.filteredCubicChartZeroEquivCoordinateRing_y
#print axioms VasiuICM.filteredCubicChartZeroEquivCoordinateRing_constant

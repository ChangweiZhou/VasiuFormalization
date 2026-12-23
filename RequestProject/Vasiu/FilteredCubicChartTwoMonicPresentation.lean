import RequestProject.Vasiu.HomogeneousChartTwoPolynomialEquiv
import RequestProject.Vasiu.FilteredCubicChartTwoMonicRegular

/-! The literal chart two of the filtered cubic is the monic cubic quotient.
The inner variable is the actual ratio X0/X2 and the outer variable X1/X2. -/
noncomputable section
universe u
open HomogeneousLocalization Polynomial
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type u} [CommRing R]

theorem chartTwoPolynomialEquiv_filteredCubicElement (a1 a2 a3 a4 a6 : R) :
    homogeneousChartTwoPolynomialEquiv (R := R)
      (homogeneousCubicChartElement (filteredWeierstrassCubic a1 a2 a3 a4 a6)
        (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) 2) =
      -(filteredCubicChartTwoMonicPolynomial a1 a2 a3 a4 a6) := by
  change chartTwoAwayToPolynomial (R := R) (Away.mk _ _ 3 _ _) = _
  rw [chartTwoAwayToPolynomial_mk]
  simp only [filteredWeierstrassCubic,filteredCubicChartTwoMonicPolynomial,map_sub,map_mul,map_pow,map_add,map_neg,map_one,
    MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_C,RingHom.comp_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, Matrix.cons_val_one,one_pow,mul_one,one_mul]
  ring

/-- No independent model is assumed: the quotient equivalence is induced
by the explicit two-chart dehomogenization map and the exact ideal image. -/
def filteredCubicChartTwoEquivMonicQuotient (a1 a2 a3 a4 a6 : R) :
    HomogeneousCubicChartRing (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) 2 ≃+*
      AdjoinRoot (filteredCubicChartTwoMonicPolynomial a1 a2 a3 a4 a6) :=
  Ideal.quotientEquiv
    (homogeneousCubicChartIdeal (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) 2)
    (Ideal.span {(filteredCubicChartTwoMonicPolynomial a1 a2 a3 a4 a6)})
    (homogeneousChartTwoPolynomialEquiv (R := R)) (by
      rw [homogeneousCubicChartIdeal,Ideal.map_span,Set.image_singleton]
      exact (Ideal.span_singleton_neg _).symm.trans
        (congrArg (fun z : R[X][X] => Ideal.span {z})
          (chartTwoPolynomialEquiv_filteredCubicElement a1 a2 a3 a4 a6).symm))

/-- Exact v-coordinate, not an unspecified generator of an isomorphic ring. -/
theorem filteredCubicChartTwoEquivMonicQuotient_v (a1 a2 a3 a4 a6 : R) :
    filteredCubicChartTwoEquivMonicQuotient a1 a2 a3 a4 a6
      (homogeneousCubicChartCoordinate (filteredWeierstrassCubic a1 a2 a3 a4 a6)
        (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) 2 0) =
      AdjoinRoot.mk
        (filteredCubicChartTwoMonicPolynomial a1 a2 a3 a4 a6) (Polynomial.C Polynomial.X) := by
  change Ideal.quotientEquiv _ _ _ _
    (Ideal.Quotient.mk _ (homogeneousCoordinateAwayRatio (R := R) 2 0)) = _
  rw [Ideal.quotientEquiv_mk]
  change Ideal.Quotient.mk _ (chartTwoAwayToPolynomial (R := R)
    (homogeneousCoordinateAwayRatio (R := R) 2 0)) = _
  rw [chartTwoAwayToPolynomial_ratio]
  rfl

theorem filteredCubicChartTwoEquivMonicQuotient_u (a1 a2 a3 a4 a6 : R) :
    filteredCubicChartTwoEquivMonicQuotient a1 a2 a3 a4 a6
      (homogeneousCubicChartCoordinate (filteredWeierstrassCubic a1 a2 a3 a4 a6)
        (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) 2 1) =
      AdjoinRoot.mk
        (filteredCubicChartTwoMonicPolynomial a1 a2 a3 a4 a6) Polynomial.X := by
  change Ideal.quotientEquiv _ _ _ _
    (Ideal.Quotient.mk _ (homogeneousCoordinateAwayRatio (R := R) 2 1)) = _
  rw [Ideal.quotientEquiv_mk]
  change Ideal.Quotient.mk _ (chartTwoAwayToPolynomial (R := R)
    (homogeneousCoordinateAwayRatio (R := R) 2 1)) = _
  rw [chartTwoAwayToPolynomial_ratio]
  rfl

theorem filteredCubicChartTwoEquivMonicQuotient_constant (a1 a2 a3 a4 a6 r : R) :
    filteredCubicChartTwoEquivMonicQuotient a1 a2 a3 a4 a6
      (homogeneousCubicChartConstants (filteredWeierstrassCubic a1 a2 a3 a4 a6)
        (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) 2 r) =
      AdjoinRoot.mk
        (filteredCubicChartTwoMonicPolynomial a1 a2 a3 a4 a6) (Polynomial.C (Polynomial.C r)) := by
  change Ideal.quotientEquiv _ _ _ _
    (Ideal.Quotient.mk _ (homogeneousCoordinateAwayConstants (R := R) 2 r)) = _
  rw [Ideal.quotientEquiv_mk]
  change Ideal.Quotient.mk _ (chartTwoAwayToPolynomial (R := R)
    (homogeneousCoordinateAwayConstants (R := R) 2 r)) = _
  rw [chartTwoAwayToPolynomial_constant]
  rfl

end VasiuICM
#print axioms VasiuICM.filteredCubicChartTwoEquivMonicQuotient
#print axioms VasiuICM.filteredCubicChartTwoEquivMonicQuotient_v
#print axioms VasiuICM.filteredCubicChartTwoEquivMonicQuotient_u
#print axioms VasiuICM.filteredCubicChartTwoEquivMonicQuotient_constant

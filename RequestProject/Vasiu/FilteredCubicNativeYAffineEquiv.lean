import RequestProject.Vasiu.StandardModularUniversalYChart
import RequestProject.Vasiu.FilteredCubicChartTwoMonicPresentation
import RequestProject.Vasiu.FilteredCubicChartZeroCoordinateRing

/-! Exact alignment of the literal filtered Y chart with the original native
Y-affine quotient. The bivariate variables really are exchanged: filtered
uses inner v, outer u; native uses inner u, outer v. -/
noncomputable section
universe u
open Polynomial
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type u} [CommRing R] (a1 a2 a3 a4 a6 : R)

theorem filteredCubicChartTwoMonicPolynomial_swap :
    Polynomial.Bivariate.swap (filteredCubicChartTwoMonicPolynomial a1 a2 a3 a4 a6) =
      - WeierstrassCubicYChart.yPolynomial (filteredAffineWeierstrassCurve a1 a2 a3 a4 a6) := by
  simp only [filteredCubicChartTwoMonicPolynomial,
    WeierstrassCubicYChart.yPolynomial,WeierstrassCubicYChart.yDehomogenize,
    WeierstrassCurve.Projective.polynomial,filteredAffineWeierstrassCurve,
    map_add,map_sub,map_mul,map_pow,map_neg,
    Polynomial.Bivariate.swap_X,Polynomial.Bivariate.swap_Y,Polynomial.Bivariate.swap_C_C,
    MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_C,RingHom.comp_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Fin.succ_zero_eq_one,
    one_pow,mul_one,one_mul]
  ring

def filteredCubicMonicQuotientEquivNativeYAffine :
    AdjoinRoot (filteredCubicChartTwoMonicPolynomial a1 a2 a3 a4 a6) ≃+*
      WeierstrassCubicYChart.YAffineRing (filteredAffineWeierstrassCurve a1 a2 a3 a4 a6) :=
  Ideal.quotientEquiv _ _ Polynomial.Bivariate.swap.toRingEquiv (by
    rw [WeierstrassCubicYChart.yIdeal,Ideal.map_span,Set.image_singleton]
    change Ideal.span {(WeierstrassCubicYChart.yPolynomial
      (filteredAffineWeierstrassCurve a1 a2 a3 a4 a6))} =
      Ideal.span {Polynomial.Bivariate.swap (filteredCubicChartTwoMonicPolynomial a1 a2 a3 a4 a6)}
    rw [filteredCubicChartTwoMonicPolynomial_swap,Ideal.span_singleton_neg])

def filteredCubicChartTwoEquivNativeYAffine :
    HomogeneousCubicChartRing (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) 2 ≃+*
      WeierstrassCubicYChart.YAffineRing (filteredAffineWeierstrassCurve a1 a2 a3 a4 a6) :=
  (filteredCubicChartTwoEquivMonicQuotient a1 a2 a3 a4 a6).trans
    (filteredCubicMonicQuotientEquivNativeYAffine a1 a2 a3 a4 a6)

theorem filteredCubicChartTwoEquivNativeYAffine_v :
    filteredCubicChartTwoEquivNativeYAffine a1 a2 a3 a4 a6
      (homogeneousCubicChartCoordinate _
        (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) 2 0) =
      WeierstrassCubicYChart.affineV (filteredAffineWeierstrassCurve a1 a2 a3 a4 a6) := by
  simp only [filteredCubicChartTwoEquivNativeYAffine,RingEquiv.trans_apply]
  rw [filteredCubicChartTwoEquivMonicQuotient_v]
  unfold filteredCubicMonicQuotientEquivNativeYAffine
  change Ideal.quotientEquiv _ _ _ _ (Ideal.Quotient.mk _ (Polynomial.C (Polynomial.X : Polynomial R))) = _
  rw [Ideal.quotientEquiv_mk]
  change Ideal.Quotient.mk _ (Polynomial.Bivariate.swap (Polynomial.C (Polynomial.X : Polynomial R))) = _
  rw [Polynomial.Bivariate.swap_X]
  rfl

theorem filteredCubicChartTwoEquivNativeYAffine_u :
    filteredCubicChartTwoEquivNativeYAffine a1 a2 a3 a4 a6
      (homogeneousCubicChartCoordinate _
        (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) 2 1) =
      WeierstrassCubicYChart.affineU (filteredAffineWeierstrassCurve a1 a2 a3 a4 a6) := by
  simp only [filteredCubicChartTwoEquivNativeYAffine,RingEquiv.trans_apply]
  rw [filteredCubicChartTwoEquivMonicQuotient_u]
  unfold filteredCubicMonicQuotientEquivNativeYAffine
  change Ideal.quotientEquiv _ _ _ _ (Ideal.Quotient.mk _ (Polynomial.X : Polynomial (Polynomial R))) = _
  rw [Ideal.quotientEquiv_mk]
  change Ideal.Quotient.mk _ (Polynomial.Bivariate.swap (Polynomial.X : Polynomial (Polynomial R))) = _
  rw [Polynomial.Bivariate.swap_Y]
  rfl

theorem filteredCubicChartTwoEquivNativeYAffine_constant (r : R) :
    filteredCubicChartTwoEquivNativeYAffine a1 a2 a3 a4 a6
      (homogeneousCubicChartConstants _
        (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) 2 r) =
      WeierstrassCubicYChart.yQuotientMap (filteredAffineWeierstrassCurve a1 a2 a3 a4 a6)
        (Polynomial.C (Polynomial.C r)) := by
  simp only [filteredCubicChartTwoEquivNativeYAffine,RingEquiv.trans_apply]
  rw [filteredCubicChartTwoEquivMonicQuotient_constant]
  unfold filteredCubicMonicQuotientEquivNativeYAffine
  change Ideal.quotientEquiv _ _ _ _ (Ideal.Quotient.mk _ (Polynomial.C (Polynomial.C r))) = _
  rw [Ideal.quotientEquiv_mk]
  change Ideal.Quotient.mk _ (Polynomial.Bivariate.swap (Polynomial.C (Polynomial.C r))) = _
  rw [Polynomial.Bivariate.swap_C_C]
  rfl
end VasiuICM
#print axioms VasiuICM.filteredCubicChartTwoMonicPolynomial_swap
#print axioms VasiuICM.filteredCubicChartTwoEquivNativeYAffine
#print axioms VasiuICM.filteredCubicChartTwoEquivNativeYAffine_v
#print axioms VasiuICM.filteredCubicChartTwoEquivNativeYAffine_u
#print axioms VasiuICM.filteredCubicChartTwoEquivNativeYAffine_constant

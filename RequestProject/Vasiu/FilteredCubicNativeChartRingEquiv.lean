import RequestProject.Vasiu.FilteredCubicNativeYAffineEquiv
import RequestProject.Vasiu.StandardModularUniversalYChartInverse

/-! Literal Z/Y homogeneous-chart ring equivalences with exact constants and
ratio readbacks. No projective scheme or group-law identification is assumed. -/
noncomputable section
universe u
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type u} [CommRing R] (a1 a2 a3 a4 a6 : R)

def filteredCubicChartZeroEquivNativeZChart :
    HomogeneousCubicChartRing (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) 0 ≃+*
      WeierstrassCubic.ZChartRing (filteredAffineWeierstrassCurve a1 a2 a3 a4 a6) :=
  (filteredCubicChartZeroEquivCoordinateRing a1 a2 a3 a4 a6).trans
    (WeierstrassCubic.zChartRingEquiv (filteredAffineWeierstrassCurve a1 a2 a3 a4 a6)).symm

def filteredCubicChartTwoEquivNativeYChart :
    HomogeneousCubicChartRing (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) 2 ≃+*
      WeierstrassCubicYChart.YChartRing (filteredAffineWeierstrassCurve a1 a2 a3 a4 a6) :=
  (filteredCubicChartTwoEquivNativeYAffine a1 a2 a3 a4 a6).trans
    (WeierstrassCubicYChart.yChartRingEquiv (filteredAffineWeierstrassCurve a1 a2 a3 a4 a6)).symm

theorem filteredCubicChartZeroEquivNativeZChart_x :
    filteredCubicChartZeroEquivNativeZChart a1 a2 a3 a4 a6
      (homogeneousCubicChartCoordinate _
        (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) 0 1) =
      WeierstrassCubic.ratio (filteredAffineWeierstrassCurve a1 a2 a3 a4 a6) 0 := by
  simp only [filteredCubicChartZeroEquivNativeZChart,RingEquiv.trans_apply]
  rw [filteredCubicChartZeroEquivCoordinateRing_x]
  exact WeierstrassCubic.affineToChart_x _

theorem filteredCubicChartZeroEquivNativeZChart_y :
    filteredCubicChartZeroEquivNativeZChart a1 a2 a3 a4 a6
      (homogeneousCubicChartCoordinate _
        (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) 0 2) =
      WeierstrassCubic.ratio (filteredAffineWeierstrassCurve a1 a2 a3 a4 a6) 1 := by
  simp only [filteredCubicChartZeroEquivNativeZChart,RingEquiv.trans_apply]
  rw [filteredCubicChartZeroEquivCoordinateRing_y]
  exact WeierstrassCubic.affineToChart_y _

theorem filteredCubicChartZeroEquivNativeZChart_constant (r : R) :
    filteredCubicChartZeroEquivNativeZChart a1 a2 a3 a4 a6
      (homogeneousCubicChartConstants _
        (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) 0 r) =
      WeierstrassCubic.zChartBaseMap (filteredAffineWeierstrassCurve a1 a2 a3 a4 a6) r := by
  simp only [filteredCubicChartZeroEquivNativeZChart,RingEquiv.trans_apply]
  rw [filteredCubicChartZeroEquivCoordinateRing_constant]
  exact WeierstrassCubic.affineToChart_base _ r

theorem filteredCubicChartTwoEquivNativeYChart_v :
    filteredCubicChartTwoEquivNativeYChart a1 a2 a3 a4 a6
      (homogeneousCubicChartCoordinate _
        (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) 2 0) =
      WeierstrassCubicYChart.yRatio (filteredAffineWeierstrassCurve a1 a2 a3 a4 a6) 2 := by
  simp only [filteredCubicChartTwoEquivNativeYChart,RingEquiv.trans_apply]
  rw [filteredCubicChartTwoEquivNativeYAffine_v]
  exact WeierstrassCubicYChart.yAffineToChart_y _

theorem filteredCubicChartTwoEquivNativeYChart_u :
    filteredCubicChartTwoEquivNativeYChart a1 a2 a3 a4 a6
      (homogeneousCubicChartCoordinate _
        (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) 2 1) =
      WeierstrassCubicYChart.yRatio (filteredAffineWeierstrassCurve a1 a2 a3 a4 a6) 0 := by
  simp only [filteredCubicChartTwoEquivNativeYChart,RingEquiv.trans_apply]
  rw [filteredCubicChartTwoEquivNativeYAffine_u]
  exact WeierstrassCubicYChart.yAffineToChart_x _

theorem filteredCubicChartTwoEquivNativeYChart_constant (r : R) :
    filteredCubicChartTwoEquivNativeYChart a1 a2 a3 a4 a6
      (homogeneousCubicChartConstants _
        (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) 2 r) =
      WeierstrassCubicYChart.yChartBaseMap (filteredAffineWeierstrassCurve a1 a2 a3 a4 a6) r := by
  simp only [filteredCubicChartTwoEquivNativeYChart,RingEquiv.trans_apply]
  rw [filteredCubicChartTwoEquivNativeYAffine_constant]
  exact WeierstrassCubicYChart.yAffineToChart_base _ r
end VasiuICM
#print axioms VasiuICM.filteredCubicChartZeroEquivNativeZChart
#print axioms VasiuICM.filteredCubicChartTwoEquivNativeYChart
#print axioms VasiuICM.filteredCubicChartZeroEquivNativeZChart_x
#print axioms VasiuICM.filteredCubicChartZeroEquivNativeZChart_y
#print axioms VasiuICM.filteredCubicChartZeroEquivNativeZChart_constant
#print axioms VasiuICM.filteredCubicChartTwoEquivNativeYChart_v
#print axioms VasiuICM.filteredCubicChartTwoEquivNativeYChart_u
#print axioms VasiuICM.filteredCubicChartTwoEquivNativeYChart_constant

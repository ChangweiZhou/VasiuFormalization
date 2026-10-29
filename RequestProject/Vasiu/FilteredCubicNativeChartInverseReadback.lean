import RequestProject.Vasiu.FilteredCubicNativeChartRingEquiv

/-! Inverse chart readbacks with the exact permutation native [X,Y,Z] to
filtered [Z,X,Y]. These retain the actual coefficient ring. -/
noncomputable section
universe u
namespace VasiuICM
open WeierstrassCubic WeierstrassCubicYChart
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type u} [CommRing R] (a1 a2 a3 a4 a6 : R)
local notation "F" => filteredWeierstrassCubic a1 a2 a3 a4 a6
local notation "hF" => filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6
local notation "W" => filteredAffineWeierstrassCurve a1 a2 a3 a4 a6
local notation "eZ" => filteredCubicChartZeroEquivNativeZChart a1 a2 a3 a4 a6
local notation "eY" => filteredCubicChartTwoEquivNativeYChart a1 a2 a3 a4 a6

abbrev nativeToFilteredCoordinate (i : Fin 3) : Fin 3 := ![1,2,0] i

theorem filteredCubicNativeZChart_inverse_ratio (i : Fin 3) :
    (eZ).symm (ratio W i) =
      homogeneousCubicChartCoordinate F hF 0 (nativeToFilteredCoordinate i) := by
  apply (eZ).injective
  rw [(eZ).apply_symm_apply]
  fin_cases i
  · exact (filteredCubicChartZeroEquivNativeZChart_x a1 a2 a3 a4 a6).symm
  · exact (filteredCubicChartZeroEquivNativeZChart_y a1 a2 a3 a4 a6).symm
  · change ratio W 2 = eZ (homogeneousCubicChartCoordinate F hF 0 0)
    rw [homogeneousCubicChartCoordinate_self,map_one]
    apply (zChartRingEquiv W).injective
    change chartToAffine W (ratio W 2) = chartToAffine W 1
    rw [chartToAffine_ratio_two,map_one]

theorem filteredCubicNativeYChart_inverse_ratio (i : Fin 3) :
    (eY).symm (yRatio W i) =
      homogeneousCubicChartCoordinate F hF 2 (nativeToFilteredCoordinate i) := by
  apply (eY).injective
  rw [(eY).apply_symm_apply]
  fin_cases i
  · exact (filteredCubicChartTwoEquivNativeYChart_u a1 a2 a3 a4 a6).symm
  · change yRatio W 1 = eY (homogeneousCubicChartCoordinate F hF 2 2)
    rw [homogeneousCubicChartCoordinate_self,map_one]
    apply (yChartRingEquiv W).injective
    change yChartToAffine W (yRatio W 1) = yChartToAffine W 1
    rw [yChartToAffine_yRatio_one,map_one]
  · exact (filteredCubicChartTwoEquivNativeYChart_v a1 a2 a3 a4 a6).symm

theorem filteredCubicNativeZChart_inverse_constant (r : R) :
    (eZ).symm (zChartBaseMap W r) = homogeneousCubicChartConstants F hF 0 r := by
  apply (eZ).injective
  rw [(eZ).apply_symm_apply]
  exact (filteredCubicChartZeroEquivNativeZChart_constant a1 a2 a3 a4 a6 r).symm

theorem filteredCubicNativeYChart_inverse_constant (r : R) :
    (eY).symm (yChartBaseMap W r) = homogeneousCubicChartConstants F hF 2 r := by
  apply (eY).injective
  rw [(eY).apply_symm_apply]
  exact (filteredCubicChartTwoEquivNativeYChart_constant a1 a2 a3 a4 a6 r).symm

end VasiuICM
#print axioms VasiuICM.filteredCubicNativeZChart_inverse_ratio
#print axioms VasiuICM.filteredCubicNativeYChart_inverse_ratio

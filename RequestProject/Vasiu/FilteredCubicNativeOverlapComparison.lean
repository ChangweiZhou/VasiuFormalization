import RequestProject.Vasiu.FilteredCubicNativeChartInverseReadback
import RequestProject.Vasiu.HomogeneousCubicOverlapCoordinateTransition
import RequestProject.Vasiu.HomogeneousCubicOverlapConstants
import RequestProject.Vasiu.NativeCubicChartCompatibility

/-! Actual filtered/native Z/Y overlap compatibility. The native product
map is constructed by localization; none of its commutation is assumed. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
open WeierstrassCubic WeierstrassCubicYChart
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type u} [CommRing R] (a1 a2 a3 a4 a6 : R)
local notation "F" => filteredWeierstrassCubic a1 a2 a3 a4 a6
local notation "hF" => filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6
local notation "W" => filteredAffineWeierstrassCurve a1 a2 a3 a4 a6

def filteredCubicNativeOverlapZMap : ZChartRing W →+* HomogeneousCubicOverlapRing F hF 0 2 :=
  (homogeneousCubicOverlapQuotientLeft F hF 0 2).comp
    (filteredCubicChartZeroEquivNativeZChart a1 a2 a3 a4 a6).symm.toRingHom

def filteredCubicNativeOverlapYMap : YChartRing W →+* HomogeneousCubicOverlapRing F hF 0 2 :=
  (homogeneousCubicOverlapQuotientRight F hF 0 2).comp
    (filteredCubicChartTwoEquivNativeYChart a1 a2 a3 a4 a6).symm.toRingHom

theorem filteredCubicNativeOverlapZMap_isUnit :
    IsUnit (filteredCubicNativeOverlapZMap a1 a2 a3 a4 a6 (ratio W 1)) := by
  simp only [filteredCubicNativeOverlapZMap,RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,RingHom.coe_coe,
    filteredCubicNativeZChart_inverse_ratio]
  exact homogeneousCubicOverlapCoordinate_isUnit F hF 0 2

theorem filteredCubicNativeOverlap_constants (r : R) :
    filteredCubicNativeOverlapZMap a1 a2 a3 a4 a6 (zChartBaseMap W r) =
      filteredCubicNativeOverlapYMap a1 a2 a3 a4 a6 (yChartBaseMap W r) := by
  simp only [filteredCubicNativeOverlapZMap,filteredCubicNativeOverlapYMap,
    RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,RingHom.coe_coe,filteredCubicNativeZChart_inverse_constant,
    filteredCubicNativeYChart_inverse_constant]
  exact homogeneousCubicOverlapQuotient_constants F hF 0 2 r

theorem filteredCubicNativeOverlap_ratios (i : Fin 3) :
    filteredCubicNativeOverlapZMap a1 a2 a3 a4 a6 (ratio W i) =
      filteredCubicNativeOverlapZMap a1 a2 a3 a4 a6 (ratio W 1) *
        filteredCubicNativeOverlapYMap a1 a2 a3 a4 a6 (yRatio W i) := by
  simp only [filteredCubicNativeOverlapZMap,filteredCubicNativeOverlapYMap,
    RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,RingHom.coe_coe,filteredCubicNativeZChart_inverse_ratio,
    filteredCubicNativeYChart_inverse_ratio]
  exact homogeneousCubicOverlapCoordinate_transition F hF 0 2 (nativeToFilteredCoordinate i)

theorem filteredCubicNativeOverlap_spec_compatible :
    Spec.map (CommRingCat.ofHom (filteredCubicNativeOverlapZMap a1 a2 a3 a4 a6)) ≫
      Proj.awayι (degree W) (z W) (z_mem_degree W) (by decide) =
    Spec.map (CommRingCat.ofHom (filteredCubicNativeOverlapYMap a1 a2 a3 a4 a6)) ≫
      Proj.awayι (degree W) (y W) (y_mem_degree W) (by decide) :=
  nativeZYChart_spec_compatible W _ _
    (filteredCubicNativeOverlapZMap_isUnit a1 a2 a3 a4 a6)
    (filteredCubicNativeOverlap_constants a1 a2 a3 a4 a6)
    (filteredCubicNativeOverlap_ratios a1 a2 a3 a4 a6)

end VasiuICM
#print axioms VasiuICM.filteredCubicNativeOverlap_spec_compatible

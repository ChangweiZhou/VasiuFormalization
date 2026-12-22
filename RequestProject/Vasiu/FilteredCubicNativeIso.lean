import RequestProject.Vasiu.FilteredCubicNativePreimage
import RequestProject.Vasiu.FilteredCubicIsIsoOfCharts
import RequestProject.Vasiu.WeierstrassCubicChartCover

/-! The produced global map is an isomorphism, by its actual cartesian
Z/Y chart squares and the native target cover. -/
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

theorem filteredCubicToNativeProjective_zero_isPullback :
    IsPullback
      (Spec.map (CommRingCat.ofHom
        (filteredCubicChartZeroEquivNativeZChart a1 a2 a3 a4 a6).symm.toRingHom))
      (homogeneousCubicChartToScheme F hF 0)
      (Proj.awayι (degree W) (z W) (z_mem_degree W) (by decide))
      (filteredCubicToNativeProjective a1 a2 a3 a4 a6) := by
  apply IsOpenImmersion.isPullback
  · exact filteredCubicToNativeProjective_chart a1 a2 a3 a4 a6 0
  · rw [Proj.opensRange_awayι]
    exact filteredCubicToNativeProjective_preimage_coordinate a1 a2 a3 a4 a6 2

theorem filteredCubicToNativeProjective_two_isPullback :
    IsPullback
      (Spec.map (CommRingCat.ofHom
        (filteredCubicChartTwoEquivNativeYChart a1 a2 a3 a4 a6).symm.toRingHom))
      (homogeneousCubicChartToScheme F hF 2)
      (Proj.awayι (degree W) (y W) (y_mem_degree W) (by decide))
      (filteredCubicToNativeProjective a1 a2 a3 a4 a6) := by
  apply IsOpenImmersion.isPullback
  · exact filteredCubicToNativeProjective_chart a1 a2 a3 a4 a6 1
  · rw [Proj.opensRange_awayι]
    exact filteredCubicToNativeProjective_preimage_coordinate a1 a2 a3 a4 a6 1

theorem filteredCubicToNativeProjective_isIso :
    IsIso (filteredCubicToNativeProjective a1 a2 a3 a4 a6) := by
  let e0 := Scheme.Spec.mapIso
    (filteredCubicChartZeroEquivNativeZChart a1 a2 a3 a4 a6).symm.toCommRingCatIso.op
  let e2 := Scheme.Spec.mapIso
    (filteredCubicChartTwoEquivNativeYChart a1 a2 a3 a4 a6).symm.toCommRingCatIso.op
  apply isIso_of_two_cartesian_open_charts
    (filteredCubicToNativeProjective a1 a2 a3 a4 a6)
    (Proj.awayι (degree W) (z W) (z_mem_degree W) (by decide))
    (Proj.awayι (degree W) (y W) (y_mem_degree W) (by decide))
    (homogeneousCubicChartToScheme F hF 0) (homogeneousCubicChartToScheme F hF 2)
    e0.hom e2.hom
  · exact filteredCubicToNativeProjective_zero_isPullback a1 a2 a3 a4 a6
  · exact filteredCubicToNativeProjective_two_isPullback a1 a2 a3 a4 a6
  · rw [Proj.opensRange_awayι,Proj.opensRange_awayι]
    simpa only [sup_comm] using! y_z_basicOpen_cover W

def filteredCubicNativeProjectiveIso : HomogeneousCubicScheme F hF ≅ projectiveScheme W := by
  letI := filteredCubicToNativeProjective_isIso a1 a2 a3 a4 a6
  exact asIso (filteredCubicToNativeProjective a1 a2 a3 a4 a6)

@[simp] theorem filteredCubicNativeProjectiveIso_hom :
    (filteredCubicNativeProjectiveIso a1 a2 a3 a4 a6).hom =
      filteredCubicToNativeProjective a1 a2 a3 a4 a6 := rfl

end VasiuICM
#print axioms VasiuICM.filteredCubicToNativeProjective_isIso
#print axioms VasiuICM.filteredCubicNativeProjectiveIso

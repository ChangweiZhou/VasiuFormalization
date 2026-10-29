import RequestProject.Vasiu.FilteredCubicNativeGluing
import RequestProject.Vasiu.NativeCubicChartCoordinatePreimage

/-! Exact chart inverse images for the produced global filtered/native map. -/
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
local notation "C" => filteredCubicTwoChartOpenCover a1 a2 a3 a4 a6

theorem filteredCubicToNativeProjective_preimage_coordinate (i : Fin 3) :
    filteredCubicToNativeProjective a1 a2 a3 a4 a6 ⁻¹ᵁ
      Proj.basicOpen (degree W) (coord W i) =
    (homogeneousCubicChartToScheme F hF (nativeToFilteredCoordinate i)).opensRange := by
  have hc (j : Fin 2) :
      (C).f j ⁻¹ᵁ (filteredCubicToNativeProjective a1 a2 a3 a4 a6 ⁻¹ᵁ
        Proj.basicOpen (degree W) (coord W i)) =
      (C).f j ⁻¹ᵁ
        (homogeneousCubicChartToScheme F hF (nativeToFilteredCoordinate i)).opensRange := by
    rw [← Scheme.Hom.comp_preimage,filteredCubicToNativeProjective_chart]
    fin_cases j
    · change (Spec.map (CommRingCat.ofHom
          (filteredCubicChartZeroEquivNativeZChart a1 a2 a3 a4 a6).symm.toRingHom) ≫
          Proj.awayι (degree W) (z W) (z_mem_degree W) (by decide)) ⁻¹ᵁ _ =
        homogeneousCubicChartToScheme F hF 0 ⁻¹ᵁ _
      rw [Scheme.Hom.comp_preimage,nativeZChart_preimage_coordinate,SpecMap_preimage_basicOpen]
      change PrimeSpectrum.basicOpen
          ((filteredCubicChartZeroEquivNativeZChart a1 a2 a3 a4 a6).symm (ratio W i)) = _
      rw [filteredCubicNativeZChart_inverse_ratio,homogeneousCubicChartToScheme_opensRange,
        homogeneousCubicChartToScheme_preimage_coordinate_open]
    · change (Spec.map (CommRingCat.ofHom
          (filteredCubicChartTwoEquivNativeYChart a1 a2 a3 a4 a6).symm.toRingHom) ≫
          Proj.awayι (degree W) (y W) (y_mem_degree W) (by decide)) ⁻¹ᵁ _ =
        homogeneousCubicChartToScheme F hF 2 ⁻¹ᵁ _
      rw [Scheme.Hom.comp_preimage,nativeYChart_preimage_coordinate,SpecMap_preimage_basicOpen]
      change PrimeSpectrum.basicOpen
          ((filteredCubicChartTwoEquivNativeYChart a1 a2 a3 a4 a6).symm (yRatio W i)) = _
      rw [filteredCubicNativeYChart_inverse_ratio,homogeneousCubicChartToScheme_opensRange,
        homogeneousCubicChartToScheme_preimage_coordinate_open]
  ext x
  have hx : x ∈ (homogeneousCubicChartToScheme F hF 0).opensRange ⊔
      (homogeneousCubicChartToScheme F hF 2).opensRange := by
    rw [filteredCubic_chartZero_sup_chartTwo]
    trivial
  rcases hx with hx | hx
  · change x ∈ Set.range (homogeneousCubicChartToScheme F hF 0) at hx
    obtain ⟨y,rfl⟩ := hx
    exact (congrArg (fun U => y ∈ U) (hc 0)).to_iff
  · change x ∈ Set.range (homogeneousCubicChartToScheme F hF 2) at hx
    obtain ⟨y,rfl⟩ := hx
    exact (congrArg (fun U => y ∈ U) (hc 1)).to_iff

end VasiuICM
#print axioms VasiuICM.filteredCubicToNativeProjective_preimage_coordinate

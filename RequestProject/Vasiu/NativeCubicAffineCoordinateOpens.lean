import RequestProject.Vasiu.NativeCubicChartCoordinatePreimage
import RequestProject.Vasiu.NativeCubicChartInclusionReadbacks
import RequestProject.Vasiu.NativeCubicPuncturedAffineChart
import RequestProject.Vasiu.WeierstrassCubicInputCover

/-! Actual coordinate opens for the native affine/Y charts and x-local chart. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.WeierstrassCubic
open WeierstrassCubicYChart
variable {R : Type u} [CommRing R] (W : WeierstrassCurve R)

theorem nativeAffineChart_preimage_x :
    affineChartInclusion W ⁻¹ᵁ Proj.basicOpen (degree W) (coord W 0) =
      PrimeSpectrum.basicOpen (affineX W) := by
  rw [affineChartInclusion_eq_spec_away, Scheme.Hom.comp_preimage,
    nativeZChart_preimage_coordinate, SpecMap_preimage_basicOpen]
  change PrimeSpectrum.basicOpen (chartToAffine W (ratio W 0)) = _
  rw [chartToAffine_ratio_zero]

theorem nativeAffineChart_preimage_y :
    affineChartInclusion W ⁻¹ᵁ (inputYChartInclusion W).opensRange =
      PrimeSpectrum.basicOpen (affineY W) := by
  rw [inputYChartInclusion_opensRange]
  change affineChartInclusion W ⁻¹ᵁ Proj.basicOpen (degree W) (coord W 1) = _
  rw [affineChartInclusion_eq_spec_away, Scheme.Hom.comp_preimage,
    nativeZChart_preimage_coordinate, SpecMap_preimage_basicOpen]
  change PrimeSpectrum.basicOpen (chartToAffine W (ratio W 1)) = _
  rw [chartToAffine_ratio_one]

theorem nativeInputYChart_preimage_x :
    inputYChartInclusion W ⁻¹ᵁ Proj.basicOpen (degree W) (coord W 0) =
      PrimeSpectrum.basicOpen (affineU W) := by
  rw [inputYChartInclusion_eq_spec_away, Scheme.Hom.comp_preimage,
    nativeYChart_preimage_coordinate, SpecMap_preimage_basicOpen]
  change PrimeSpectrum.basicOpen (yChartToAffine W (yRatio W 0)) = _
  rw [yChartToAffine_yRatio_zero]

variable {K : Type u} [Field K] (V : WeierstrassCurve K)

theorem nativePuncturedAffineChart_opensRange :
    (nativePuncturedAffineChart V).opensRange =
      (affineChartInclusion V).opensRange ⊓ Proj.basicOpen (degree V) (coord V 0) := by
  have hl : (Spec.map (CommRingCat.ofHom (algebraMap (AffineCoordinateRing V)
      (Localization.Away (affineX V))))).opensRange = PrimeSpectrum.basicOpen (affineX V) := by
    apply TopologicalSpace.Opens.ext
    exact PrimeSpectrum.localization_away_comap_range (Localization.Away (affineX V)) (affineX V)
  dsimp only [nativePuncturedAffineChart]
  rw [Scheme.Hom.opensRange_comp, hl,
    ← nativeAffineChart_preimage_x, Scheme.Hom.image_preimage_eq_opensRange_inf]

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeAffineChart_preimage_x
#print axioms VasiuICM.WeierstrassCubic.nativeAffineChart_preimage_y
#print axioms VasiuICM.WeierstrassCubic.nativeInputYChart_preimage_x
#print axioms VasiuICM.WeierstrassCubic.nativePuncturedAffineChart_opensRange

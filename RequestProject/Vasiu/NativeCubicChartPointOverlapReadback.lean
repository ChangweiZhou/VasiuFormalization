import RequestProject.Vasiu.NativeCubicChartPointOverlapRatios
import RequestProject.Vasiu.NativeCubicChartInclusionReadbacks

/-! Actual reverse affine/Y-chart coordinate readback, using opaque native
chart inclusion identities to avoid unfolding the large Proj structures. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomogeneousLocalization
namespace VasiuICM.WeierstrassCubic
open WeierstrassCubicYChart
variable {R C : Type u} [CommRing R] [CommRing C] (W : WeierstrassCurve R)

/-- Literal affine/y-affine coordinates recovered from equality of their
actual projective scheme points; only the Z-chart y coordinate is a unit. -/
theorem affineYChart_coordinates_of_spec_eq
    (fz : AffineCoordinateRing W →+* C) (fy : YAffineRing W →+* C)
    (hy : IsUnit (fz (affineY W)))
    (he : Spec.map (CommRingCat.ofHom fz) ≫ affineChartInclusion W =
      Spec.map (CommRingCat.ofHom fy) ≫ inputYChartInclusion W) :
    fz (affineX W) * fy (affineV W) = fy (affineU W) ∧
      fz (affineY W) * fy (affineV W) = 1 := by
  rw [affineChartInclusion_eq_spec_away, inputYChartInclusion_eq_spec_away] at he
  have he' : Spec.map (CommRingCat.ofHom (fz.comp (chartToAffine W))) ≫
      Proj.awayι (degree W) (z W) (z_mem_degree W) (by decide) =
      Spec.map (CommRingCat.ofHom (fy.comp (yChartToAffine W))) ≫
      Proj.awayι (degree W) (y W) (y_mem_degree W) (by decide) := by
    -- Mathlib v4.31: `simp` rewrites only one side here, so split the chain.
    refine Eq.trans ?_ (he.trans ?_)
    · conv_lhs => rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
    · rw [show CommRingCat.ofHom (fy.comp (yChartToAffine W)) =
          CommRingCat.ofHom (yChartToAffine W) ≫ CommRingCat.ofHom fy from rfl,
        Spec.map_comp, Category.assoc]
  have hy' : IsUnit ((fz.comp (chartToAffine W)) (ratio W 1)) := by
    simpa only [RingHom.comp_apply, chartToAffine_ratio_one] using! hy
  have h0 := nativeZYChart_ratios_of_spec_eq W (fz.comp (chartToAffine W))
    (fy.comp (yChartToAffine W)) hy' he' 0
  have h2 := nativeZYChart_ratios_of_spec_eq W (fz.comp (chartToAffine W))
    (fy.comp (yChartToAffine W)) hy' he' 2
  simp only [RingHom.comp_apply, chartToAffine_ratio_zero, chartToAffine_ratio_one,
    chartToAffine_ratio_two, yChartToAffine_yRatio_zero, yChartToAffine_yRatio_two,
    map_one] at h0 h2
  refine ⟨?_, h2.symm⟩
  calc
    fz (affineX W) * fy (affineV W) =
        (fz (affineY W) * fy (affineU W)) * fy (affineV W) := by rw [h0]
    _ = fy (affineU W) * (fz (affineY W) * fy (affineV W)) := by ring
    _ = fy (affineU W) := by rw [← h2, mul_one]

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.affineYChart_coordinates_of_spec_eq

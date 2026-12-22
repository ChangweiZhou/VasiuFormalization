import RequestProject.Vasiu.NativeCubicChartCompatibility
import RequestProject.Vasiu.WeierstrassCubicInputInfinityChart

/-! Opaque readbacks for the exact existing chart inclusions. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomogeneousLocalization
namespace VasiuICM.WeierstrassCubic
open WeierstrassCubicYChart
variable {R : Type u} [CommRing R] (W : WeierstrassCurve R)

theorem affineChartInclusion_eq_spec_away : affineChartInclusion W =
    Spec.map (CommRingCat.ofHom (chartToAffine W)) ≫
      Proj.awayι (degree W) (z W) (z_mem_degree W) (by decide) := rfl

theorem inputYChartInclusion_eq_spec_away : inputYChartInclusion W =
    Spec.map (CommRingCat.ofHom (yChartToAffine W)) ≫
      Proj.awayι (degree W) (y W) (y_mem_degree W) (by decide) := by
  dsimp only [inputYChartInclusion, yChartIso]
  simp only [Iso.trans_inv, Iso.symm_inv, Category.assoc]
  rfl

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.affineChartInclusion_eq_spec_away
#print axioms VasiuICM.WeierstrassCubic.inputYChartInclusion_eq_spec_away

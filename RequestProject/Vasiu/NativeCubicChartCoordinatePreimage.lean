import RequestProject.Vasiu.StandardModularUniversalYChart

/-! Exact opens for native homogeneous quotient charts. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace VasiuICM.WeierstrassCubic
open WeierstrassCubicYChart
variable {R : Type u} [CommRing R] (W : WeierstrassCurve R)

theorem nativeZChart_preimage_coordinate (i : Fin 3) :
    Proj.awayι (degree W) (z W) (z_mem_degree W) (by decide) ⁻¹ᵁ
      Proj.basicOpen (degree W) (coord W i) = PrimeSpectrum.basicOpen (ratio W i) := by
  simpa only [Away.isLocalizationElem,pow_one,ratio] using!
    (Proj.awayι_preimage_basicOpen (𝒜 := degree W) (z_mem_degree W)
      (by decide : 0 < (1:ℕ)) (coord_mem_degree W i) (by decide : 0 < (1:ℕ)))

theorem nativeYChart_preimage_coordinate (i : Fin 3) :
    Proj.awayι (degree W) (y W) (y_mem_degree W) (by decide) ⁻¹ᵁ
      Proj.basicOpen (degree W) (coord W i) = PrimeSpectrum.basicOpen (yRatio W i) := by
  simpa only [Away.isLocalizationElem,pow_one,yRatio] using!
    (Proj.awayι_preimage_basicOpen (𝒜 := degree W) (y_mem_degree W)
      (by decide : 0 < (1:ℕ)) (coord_mem_degree W i) (by decide : 0 < (1:ℕ)))

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeZChart_preimage_coordinate
#print axioms VasiuICM.WeierstrassCubic.nativeYChart_preimage_coordinate

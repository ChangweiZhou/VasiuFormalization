import RequestProject.Vasiu.NativeCubicOverlapMapReceiver

/-! Compatibility of actual maps from a common affine source into the native
Z/Y charts, proved using the constructed product-localization map. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomogeneousLocalization
namespace VasiuICM.WeierstrassCubic
open WeierstrassCubicYChart
variable {R : Type u} [CommRing R] (W : WeierstrassCurve R)

theorem nativeZYOverlap_toProjective_comm :
    Spec.map (CommRingCat.ofHom (nativeZYOverlapLeft W)) ≫
      Proj.awayι (degree W) (z W) (z_mem_degree W) (by decide) =
    Spec.map (CommRingCat.ofHom (nativeZYOverlapRight W)) ≫
      Proj.awayι (degree W) (y W) (y_mem_degree W) (by decide) := by
  dsimp only [nativeZYOverlapLeft,nativeZYOverlapRight]
  rw [Proj.SpecMap_awayMap_awayι,Proj.SpecMap_awayMap_awayι]

theorem nativeZYChart_spec_compatible
    {C : Type u} [CommRing C] (f : ZChartRing W →+* C)
    (g : YChartRing W →+* C) (hf : IsUnit (f (ratio W 1)))
    (hc : ∀ r, f (zChartBaseMap W r) = g (yChartBaseMap W r))
    (ht : ∀ i : Fin 3, f (ratio W i) = f (ratio W 1) * g (yRatio W i)) :
    Spec.map (CommRingCat.ofHom f) ≫
      Proj.awayι (degree W) (z W) (z_mem_degree W) (by decide) =
    Spec.map (CommRingCat.ofHom g) ≫
      Proj.awayι (degree W) (y W) (y_mem_degree W) (by decide) := by
  have hl : (nativeZYOverlapLift W f hf).comp (nativeZYOverlapLeft W) = f := by
    ext x
    exact nativeZYOverlapLift_left W f hf x
  have hr := nativeZYOverlapLift_right W f hf g hc ht
  have hlS := congrArg (fun q => Spec.map (CommRingCat.ofHom q)) hl
  have hrS := congrArg (fun q => Spec.map (CommRingCat.ofHom q)) hr
  simp only [CommRingCat.ofHom_comp,Spec.map_comp] at hlS hrS
  rw [← hlS,Category.assoc,nativeZYOverlap_toProjective_comm,← Category.assoc,hrS]

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeZYChart_spec_compatible

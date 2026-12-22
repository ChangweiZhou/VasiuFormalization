import RequestProject.Vasiu.NativeCubicChartCompatibility

/-! Reverse coordinate readback from equality of actual Z/Y chart scheme maps.
The overlap is the genuine homogeneous product localization. No coordinate
compatibility premise is supplied: it is recovered by cancellation of the
native Y-chart open immersion and faithfulness of Spec.
-/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomogeneousLocalization
namespace VasiuICM.WeierstrassCubic
open WeierstrassCubicYChart
variable {R C : Type u} [CommRing R] [CommRing C] (W : WeierstrassCurve R)

 theorem nativeZYChart_ratios_of_spec_eq (f : ZChartRing W →+* C)
    (g : YChartRing W →+* C) (hf : IsUnit (f (ratio W 1)))
    (he : Spec.map (CommRingCat.ofHom f) ≫
      Proj.awayι (degree W) (z W) (z_mem_degree W) (by decide) =
      Spec.map (CommRingCat.ofHom g) ≫
      Proj.awayι (degree W) (y W) (y_mem_degree W) (by decide)) (i : Fin 3) :
    f (ratio W i) = f (ratio W 1) * g (yRatio W i) := by
  let l := nativeZYOverlapLift W f hf
  have hl : l.comp (nativeZYOverlapLeft W) = f := by
    ext x
    exact nativeZYOverlapLift_left W f hf x
  have hlS := congrArg (fun q => Spec.map (CommRingCat.ofHom q)) hl
  simp only [CommRingCat.ofHom_comp, Spec.map_comp] at hlS
  have hrS : Spec.map (CommRingCat.ofHom (l.comp (nativeZYOverlapRight W))) =
      Spec.map (CommRingCat.ofHom g) := by
    apply (cancel_mono (Proj.awayι (degree W) (y W) (y_mem_degree W) (by decide))).mp
    calc
      Spec.map (CommRingCat.ofHom (l.comp (nativeZYOverlapRight W))) ≫
          Proj.awayι (degree W) (y W) (y_mem_degree W) (by decide) =
        Spec.map (CommRingCat.ofHom l) ≫
          (Spec.map (CommRingCat.ofHom (nativeZYOverlapRight W)) ≫
            Proj.awayι (degree W) (y W) (y_mem_degree W) (by decide)) := by
              simp only [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
      _ = Spec.map (CommRingCat.ofHom l) ≫
          (Spec.map (CommRingCat.ofHom (nativeZYOverlapLeft W)) ≫
            Proj.awayι (degree W) (z W) (z_mem_degree W) (by decide)) := by
              rw [← nativeZYOverlap_toProjective_comm W]
      _ = Spec.map (CommRingCat.ofHom f) ≫
          Proj.awayι (degree W) (z W) (z_mem_degree W) (by decide) := by
            rw [← Category.assoc, hlS]
      _ = _ := he
  have hr : l.comp (nativeZYOverlapRight W) = g :=
    congrArg CommRingCat.Hom.hom (Spec.map_injective hrS)
  have hp := congrArg l (nativeZYOverlap_ratio_transition W i)
  have hri := RingHom.congr_fun hr (yRatio W i)
  change l (nativeZYOverlapRight W (yRatio W i)) = g (yRatio W i) at hri
  have hleft (x : ZChartRing W) : l (nativeZYOverlapLeft W x) = f x :=
    nativeZYOverlapLift_left W f hf x
  simp only [map_mul, hleft] at hp
  rwa [hri] at hp

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeZYChart_ratios_of_spec_eq

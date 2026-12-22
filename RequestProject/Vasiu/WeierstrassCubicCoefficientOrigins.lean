import RequestProject.Vasiu.WeierstrassCubicProjectiveCoefficientMap
import RequestProject.Vasiu.WeierstrassCubicOriginSectionComparison

/-! # The actual coefficient morphism on affine charts and at the origin -/
noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory Limits WeierstrassCubicYChart
universe u
variable {A B : Type u} [CommRing A] [CommRing B]
variable (W : WeierstrassCurve A) (f : A →+* B)

@[reassoc] theorem affineChartInclusion_projectiveCoefficientMap :
    affineChartInclusion (W.map f) ≫ projectiveCoefficientMap W f =
      Spec.map (CommRingCat.ofHom (affineCoefficientMap W f)) ≫ affineChartInclusion W := by
  change (Spec.map (CommRingCat.ofHom (chartToAffine (W.map f))) ≫
    Proj.awayι (degree (W.map f)) (z (W.map f)) (z_mem_degree (W.map f)) (by decide)) ≫
      projectiveCoefficientMap W f =
    Spec.map (CommRingCat.ofHom (affineCoefficientMap W f)) ≫
      Spec.map (CommRingCat.ofHom (chartToAffine W)) ≫
        Proj.awayι (degree W) (z W) (z_mem_degree W) (by decide)
  rw [Category.assoc, zAwayι_projectiveCoefficientMap]
  rw [← Category.assoc, ← Spec.map_comp, ← Category.assoc, ← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  exact zChartCoefficientMap_toAffine W f

private theorem inputYChartInclusion_eq_specMap (V : WeierstrassCurve A) :
    inputYChartInclusion V = Spec.map (CommRingCat.ofHom (yChartToAffine V)) ≫
      Proj.awayι (degree V) (y V) (y_mem_degree V) (by decide) := by
  simp only [inputYChartInclusion, yChartIso, Iso.trans_inv, Iso.symm_inv, Category.assoc]
  rfl

@[reassoc] theorem inputYChartInclusion_projectiveCoefficientMap :
    inputYChartInclusion (W.map f) ≫ projectiveCoefficientMap W f =
      Spec.map (CommRingCat.ofHom (yAffineCoefficientMap W f)) ≫ inputYChartInclusion W := by
  rw [inputYChartInclusion_eq_specMap, inputYChartInclusion_eq_specMap]
  rw [Category.assoc, yAwayι_projectiveCoefficientMap]
  rw [← Category.assoc, ← Spec.map_comp, ← Category.assoc, ← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  exact yChartCoefficientMap_toAffine W f

theorem yOriginRingHom_coefficient :
    (yOriginRingHom (W.map f)).comp (yAffineCoefficientMap W f) =
      f.comp (yOriginRingHom W) := by
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro a
      change yOriginRingHom (W.map f)
        (yAffineCoefficientMap W f ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a)) =
          f (yOriginRingHom W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a))
      simp only [yAffineCoefficientMap_base, yOriginRingHom_base]
    · change yOriginRingHom (W.map f) (yAffineCoefficientMap W f (affineU W)) =
        f (yOriginRingHom W (affineU W))
      simp only [yAffineCoefficientMap_U, yOriginRingHom_U, map_zero]
  · change yOriginRingHom (W.map f) (yAffineCoefficientMap W f (affineV W)) =
      f (yOriginRingHom W (affineV W))
    simp only [yAffineCoefficientMap_V, yOriginRingHom_V, map_zero]

/-- The actual projective coefficient morphism preserves the actual unit section. -/
@[reassoc] theorem yOriginSection_projectiveCoefficientMap :
    yOriginSection (W.map f) ≫ projectiveCoefficientMap W f =
      Spec.map (CommRingCat.ofHom f) ≫ yOriginSection W := by
  simp only [yOriginSection, Category.assoc,
    inputYChartInclusion_projectiveCoefficientMap]
  rw [← Category.assoc, ← Spec.map_comp, ← Category.assoc, ← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  exact yOriginRingHom_coefficient W f

@[reassoc] theorem zeroSection_projectiveCoefficientMap :
    zeroSection (W.map f) ≫ projectiveCoefficientMap W f =
      Spec.map (CommRingCat.ofHom f) ≫ zeroSection W := by
  simpa only [← yOriginSection_eq_zeroSection] using!
    yOriginSection_projectiveCoefficientMap W f

end VasiuICM.WeierstrassCubic

import RequestProject.Vasiu.WeierstrassCubicZeroSection
import RequestProject.Vasiu.WeierstrassCubicProjectiveCoefficientMap

/-!
# Coefficient naturality of the existing zero section

The historical zero section at `[0 : 1 : 0]` commutes with the actual
projective coefficient morphism. The proof uses its existing Y-chart
augmentation and the proved coefficient compatibility of that chart.
All coefficient rings are arbitrary commutative rings.
-/

noncomputable section

namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory WeierstrassCubicYChart

universe u
variable {A B : Type u} [CommRing A] [CommRing B]
variable (W : WeierstrassCurve A) (f : A →+* B)

private theorem yAugmentation_coefficient :
    (yAugmentation (W.map f)).comp (yAffineCoefficientMap W f) =
      f.comp (yAugmentation W) := by
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro a
      change yAugmentation (W.map f)
          (yAffineCoefficientMap W f ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a)) =
        f (yAugmentation W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a))
      rw [yAffineCoefficientMap_base, yAugmentation_base, yAugmentation_base]
    · change yAugmentation (W.map f) (yAffineCoefficientMap W f (affineU W)) =
        f (yAugmentation W (affineU W))
      rw [yAffineCoefficientMap_U, yAugmentation_affineU, yAugmentation_affineU,
        map_zero]
  · change yAugmentation (W.map f) (yAffineCoefficientMap W f (affineV W)) =
      f (yAugmentation W (affineV W))
    rw [yAffineCoefficientMap_V, yAugmentation_affineV, yAugmentation_affineV,
      map_zero]

private theorem yChartAugmentation_coefficient :
    ((yAugmentation (W.map f)).comp (yChartToAffine (W.map f))).comp
        (yChartCoefficientMap W f) =
      f.comp ((yAugmentation W).comp (yChartToAffine W)) := by
  rw [RingHom.comp_assoc, yChartCoefficientMap_toAffine, ← RingHom.comp_assoc,
    yAugmentation_coefficient, RingHom.comp_assoc]

private theorem zeroSection_eq_yAway :
    zeroSection W =
      Spec.map (CommRingCat.ofHom ((yAugmentation W).comp (yChartToAffine W))) ≫
        Proj.awayι (degree W) (y W) (y_mem_degree W) (by decide) := by
  simp only [zeroSection, yChartIso, Iso.trans_inv, Iso.symm_inv, Category.assoc]
  change Spec.map (CommRingCat.ofHom (yAugmentation W)) ≫
      Spec.map (CommRingCat.ofHom (yChartToAffine W)) ≫
        Proj.awayι (degree W) (y W) (y_mem_degree W) (by decide) = _
  rw [← Category.assoc, ← Spec.map_comp]
  rfl

/-- Changing coefficients carries the existing zero section to the existing zero section. -/
theorem zeroSection_coefficientMap :
    zeroSection (W.map f) ≫ projectiveCoefficientMap W f =
      Spec.map (CommRingCat.ofHom f) ≫ zeroSection W := by
  rw [zeroSection_eq_yAway (W.map f), zeroSection_eq_yAway W,
    Category.assoc, yAwayι_projectiveCoefficientMap]
  have h :
      Spec.map (CommRingCat.ofHom
          ((yAugmentation (W.map f)).comp (yChartToAffine (W.map f)))) ≫
        Spec.map (CommRingCat.ofHom (yChartCoefficientMap W f)) =
      Spec.map (CommRingCat.ofHom f) ≫
        Spec.map (CommRingCat.ofHom ((yAugmentation W).comp (yChartToAffine W))) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact yChartAugmentation_coefficient W f
  simpa only [Category.assoc] using! congrArg
    (fun g => g ≫ Proj.awayι (degree W) (y W) (y_mem_degree W) (by decide)) h

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.zeroSection_coefficientMap

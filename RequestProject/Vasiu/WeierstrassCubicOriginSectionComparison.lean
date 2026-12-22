import RequestProject.Vasiu.WeierstrassCubicBothInfinityChart
import RequestProject.Vasiu.WeierstrassCubicZeroSection

/-! # Equality of the two existing constructions of the origin

Both augmentations evaluate the same actual Y-coordinate ring at (0,0).
This identifies the group object's unit with the zero section used by the
existing explicit tripling zero-fibre theorem.
-/
noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory WeierstrassCubicYChart
universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

theorem yOriginRingHom_eq_yAugmentation : yOriginRingHom W = yAugmentation W := by
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro a
      change yOriginRingHom W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a) =
        yAugmentation W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a)
      rw [yOriginRingHom_base, yAugmentation_base]
    · change yOriginRingHom W (affineU W) = yAugmentation W (affineU W)
      rw [yOriginRingHom_U, yAugmentation_affineU]
  · change yOriginRingHom W (affineV W) = yAugmentation W (affineV W)
    rw [yOriginRingHom_V, yAugmentation_affineV]

theorem yOriginSection_eq_zeroSection : yOriginSection W = zeroSection W := by
  simp only [yOriginSection, zeroSection, yOriginRingHom_eq_yAugmentation,
    inputYChartInclusion]

end VasiuICM.WeierstrassCubic

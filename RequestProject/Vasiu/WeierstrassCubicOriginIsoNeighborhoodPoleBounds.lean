import RequestProject.Vasiu.WeierstrassCubicOriginIsoNeighborhoodPoleTransfer
import RequestProject.Vasiu.WeierstrassCubicOriginPoleFiltrationNear

/-! # Actual coordinate bounds for an arbitrary origin-preserving isomorphism

The constructed affine restriction preserves the original pole filtration.
In particular, its x and y pullbacks have the expected triangular shapes.
These bounds are conclusions from the actual geometric isomorphism.

Source-only: this new module has not yet been compiler-checked.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory
universe u
variable {A : Type u} [CommRing A] (W W' : WeierstrassCurve A)

theorem affineChartRingHomOfOriginPreservingIso_preserves_poleAtMost
    (e : projectiveScheme W ≅ projectiveScheme W')
    (hO : yOriginSection W ≫ e.hom = yOriginSection W')
    (p : AffineCoordinateRing W') (n : ℕ) (hp : HasOriginPoleAtMost W' p n) :
    HasOriginPoleAtMost W (affineChartRingHomOfOriginPreservingIso W W' e hO p) n :=
  (hasOriginPoleNear_iff_atMost W _ n).mp
    (affineChartRingHomOfOriginPreservingIso_preserves_pole W W' e hO p n hp)

theorem affineChartRingHomOfOriginPreservingIso_X_hasOriginPoleNear
    (e : projectiveScheme W ≅ projectiveScheme W')
    (hO : yOriginSection W ≫ e.hom = yOriginSection W') :
    HasOriginPoleNear W
      (affineChartRingHomOfOriginPreservingIso W W' e hO (affineX W')) 2 :=
  affineChartRingHomOfOriginPreservingIso_preserves_pole W W' e hO (affineX W') 2
    (affineX_hasOriginPoleAtMost_two W')

theorem affineChartRingHomOfOriginPreservingIso_Y_hasOriginPoleNear
    (e : projectiveScheme W ≅ projectiveScheme W')
    (hO : yOriginSection W ≫ e.hom = yOriginSection W') :
    HasOriginPoleNear W
      (affineChartRingHomOfOriginPreservingIso W W' e hO (affineY W')) 3 :=
  affineChartRingHomOfOriginPreservingIso_preserves_pole W W' e hO (affineY W') 3
    (affineY_hasOriginPoleAtMost_three W')

/-- Triangular coordinate shapes for the actual affine restriction are
derived from geometry and the already proved full pole filtration. -/
theorem affineChartRingHomOfOriginPreservingIso_coordinates
    (e : projectiveScheme W ≅ projectiveScheme W')
    (hO : yOriginSection W ≫ e.hom = yOriginSection W') :
    ∃ r b s t c : A,
      affineChartRingHomOfOriginPreservingIso W W' e hO (affineX W') =
        algebraMap A (AffineCoordinateRing W) r +
          algebraMap A (AffineCoordinateRing W) b * affineX W ∧
      affineChartRingHomOfOriginPreservingIso W W' e hO (affineY W') =
        algebraMap A (AffineCoordinateRing W) s +
          algebraMap A (AffineCoordinateRing W) t * affineX W +
          algebraMap A (AffineCoordinateRing W) c * affineY W := by
  obtain ⟨r, b, hx⟩ := (hasOriginPoleNear_two_iff W _).mp
    (affineChartRingHomOfOriginPreservingIso_X_hasOriginPoleNear W W' e hO)
  obtain ⟨s, t, c, hy⟩ := (hasOriginPoleNear_three_iff W _).mp
    (affineChartRingHomOfOriginPreservingIso_Y_hasOriginPoleNear W W' e hO)
  exact ⟨r, b, s, t, c, hx, hy⟩

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.affineChartRingHomOfOriginPreservingIso_preserves_poleAtMost
#print axioms VasiuICM.WeierstrassCubic.affineChartRingHomOfOriginPreservingIso_X_hasOriginPoleNear
#print axioms VasiuICM.WeierstrassCubic.affineChartRingHomOfOriginPreservingIso_Y_hasOriginPoleNear
#print axioms VasiuICM.WeierstrassCubic.affineChartRingHomOfOriginPreservingIso_coordinates

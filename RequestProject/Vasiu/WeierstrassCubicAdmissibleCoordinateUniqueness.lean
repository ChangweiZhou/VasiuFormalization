import RequestProject.Vasiu.WeierstrassCubicOriginIsoNeighborhoodCoordinateCoefficients
import RequestProject.Vasiu.WeierstrassCubicOriginIsoNeighborhoodUnitScale
import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange

/-! # Uniqueness of admissible coordinates on the original affine cubic

The unique polynomial-pair form determines the translation, both powers of
the unit scale, and the remaining slope. Hence two actual admissible
coordinate formulas define the same parameters only when they are equal.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic
universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

theorem admissibleCoordinates_injective (v w : WeierstrassCurve.VariableChange A)
    (hx : algebraMap A (AffineCoordinateRing W) v.r +
      algebraMap A (AffineCoordinateRing W) ((v.u : A) ^ 2) * affineX W =
      algebraMap A (AffineCoordinateRing W) w.r +
        algebraMap A (AffineCoordinateRing W) ((w.u : A) ^ 2) * affineX W)
    (hy : algebraMap A (AffineCoordinateRing W) v.t +
      algebraMap A (AffineCoordinateRing W) ((v.u : A) ^ 2 * v.s) * affineX W +
      algebraMap A (AffineCoordinateRing W) ((v.u : A) ^ 3) * affineY W =
      algebraMap A (AffineCoordinateRing W) w.t +
        algebraMap A (AffineCoordinateRing W) ((w.u : A) ^ 2 * w.s) * affineX W +
        algebraMap A (AffineCoordinateRing W) ((w.u : A) ^ 3) * affineY W) : v = w := by
  have hz : (0 : AffineCoordinateRing W) * affineY W = 0 := zero_mul (affineY W)
  obtain ⟨hr, h2, _⟩ := affineLinearCoordinates_injective W v.r ((v.u : A) ^ 2) 0
    w.r ((w.u : A) ^ 2) 0 (by simpa only [map_zero, hz, add_zero] using! hx)
  obtain ⟨ht, hs, h3⟩ := affineLinearCoordinates_injective W v.t
    ((v.u : A) ^ 2 * v.s) ((v.u : A) ^ 3) w.t
    ((w.u : A) ^ 2 * w.s) ((w.u : A) ^ 3) hy
  obtain ⟨z, _, huniq⟩ := existsUnique_unit_square_cube
    ((v.u : A) ^ 2) ((v.u : A) ^ 3) (v.u.isUnit.pow 2) (v.u.isUnit.pow 3) (by ring)
  have hu : v.u = w.u :=
    (huniq v.u ⟨rfl, rfl⟩).trans (huniq w.u ⟨h2.symm, h3.symm⟩).symm
  have hs' : v.s = w.s := by
    apply (v.u.isUnit.pow 2).mul_left_cancel
    simpa only [hu] using! hs
  exact WeierstrassCurve.VariableChange.ext hu hr hs' ht

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.admissibleCoordinates_injective

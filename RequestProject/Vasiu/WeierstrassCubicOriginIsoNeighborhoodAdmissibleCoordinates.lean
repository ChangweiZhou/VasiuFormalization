import RequestProject.Vasiu.WeierstrassCubicOriginIsoNeighborhoodCoordinateUnits
import RequestProject.Vasiu.WeierstrassCubicOriginIsoNeighborhoodUnitScale
import RequestProject.Vasiu.WeierstrassCubicTriangularCoordinateEquation
import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange

/-! # Admissible coordinate shapes for the actual original isomorphism

The actual affine restriction has unit diagonal coefficients. Its actual
cubic equation gives c² = b³, so the unique unit scale has square b and
cube c. The remaining x coefficient in y is normalized by that square.
This constructs a genuine VariableChange from the original over-base
origin-preserving projective isomorphism.

The identity of transformed Weierstrass coefficients is a separate step.
Source-only: this new module has not yet been compiler-checked.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory
universe u
variable {A : Type u} [CommRing A] (W W' : WeierstrassCurve A)

theorem affineChartRingHomOfOriginPreservingIso_admissible_coordinates
    (e : projectiveScheme W ≅ projectiveScheme W')
    (hO : yOriginSection W ≫ e.hom = yOriginSection W')
    (he : e.hom ≫ structureMorphism W' = structureMorphism W) :
    ∃ v : WeierstrassCurve.VariableChange A,
      affineChartRingHomOfOriginPreservingIso W W' e hO (affineX W') =
        algebraMap A (AffineCoordinateRing W) v.r +
          algebraMap A (AffineCoordinateRing W) ((v.u : A) ^ 2) * affineX W ∧
      affineChartRingHomOfOriginPreservingIso W W' e hO (affineY W') =
        algebraMap A (AffineCoordinateRing W) v.t +
          algebraMap A (AffineCoordinateRing W) ((v.u : A) ^ 2 * v.s) * affineX W +
          algebraMap A (AffineCoordinateRing W) ((v.u : A) ^ 3) * affineY W := by
  obtain ⟨r, b, s, t, c, hb, hc, hx, hy⟩ :=
    affineChartRingHomOfOriginPreservingIso_coordinates_units W W' e hO he
  have hbc : c ^ 2 = b ^ 3 := triangular_coordinates_leading_relation W W'
    (affineChartRingHomOfOriginPreservingIso W W' e hO)
    (affineChartRingHomOfOriginPreservingIso_base W W' e hO he) r b s t c hx hy
  obtain ⟨u, ⟨hu2, hu3⟩, _⟩ := existsUnique_unit_square_cube b c hb hc hbc
  let v : WeierstrassCurve.VariableChange A := ⟨u, r, t * (↑u⁻¹ : A) ^ 2, s⟩
  have hslope : (u : A) ^ 2 * (t * (↑u⁻¹ : A) ^ 2) = t := by
    calc
      (u : A) ^ 2 * (t * (↑u⁻¹ : A) ^ 2) = t * ((u : A) * (↑u⁻¹ : A)) ^ 2 := by ring
      _ = t := by rw [Units.mul_inv, one_pow, mul_one]
  refine ⟨v, ?_, ?_⟩
  · change affineChartRingHomOfOriginPreservingIso W W' e hO (affineX W') =
      algebraMap A (AffineCoordinateRing W) r +
        algebraMap A (AffineCoordinateRing W) ((u : A) ^ 2) * affineX W
    rw [hu2]
    exact hx
  · change affineChartRingHomOfOriginPreservingIso W W' e hO (affineY W') =
      algebraMap A (AffineCoordinateRing W) s +
        algebraMap A (AffineCoordinateRing W) ((u : A) ^ 2 * (t * (↑u⁻¹ : A) ^ 2)) * affineX W +
        algebraMap A (AffineCoordinateRing W) ((u : A) ^ 3) * affineY W
    rw [hslope, hu3]
    exact hy

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.affineChartRingHomOfOriginPreservingIso_admissible_coordinates

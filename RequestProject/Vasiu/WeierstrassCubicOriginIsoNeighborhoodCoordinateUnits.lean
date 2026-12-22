import RequestProject.Vasiu.WeierstrassCubicOriginIsoNeighborhoodAffineInverse
import RequestProject.Vasiu.WeierstrassCubicOriginIsoNeighborhoodCoordinateCoefficients

/-! # The actual triangular coordinate coefficients are units

Apply the same geometric pole argument to the inverse original
isomorphism. Composing the two actual affine maps and comparing their
original polynomial-pair coefficients gives inverses for both diagonal
coefficients. The original isomorphism is explicitly assumed over Spec A.

Source-only: this new module has not yet been compiler-checked.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory
universe u
variable {A : Type u} [CommRing A] (W W' : WeierstrassCurve A)

private theorem ringHom_eval_linear_over {B C : Type*} [CommRing B] [CommRing C]
    (ιB : A →+* B) (ιC : A →+* C) (f : B →+* C)
    (hf : ∀ a, f (ιB a) = ιC a) (x : B) (r b : A) :
    f (ιB r + ιB b * x) = ιC r + ιC b * f x := by
  rw [map_add, map_mul, hf, hf]

private theorem ringHom_eval_triangular_over {B C : Type*} [CommRing B] [CommRing C]
    (ιB : A →+* B) (ιC : A →+* C) (f : B →+* C)
    (hf : ∀ a, f (ιB a) = ιC a) (x y : B) (s t c : A) :
    f (ιB s + ιB t * x + ιB c * y) = ιC s + ιC t * f x + ιC c * f y := by
  rw [map_add, map_add, map_mul, map_mul, hf, hf, hf]

theorem affineChartRingHomOfOriginPreservingIso_coefficient_units
    (e : projectiveScheme W ≅ projectiveScheme W')
    (hO : yOriginSection W ≫ e.hom = yOriginSection W')
    (he : e.hom ≫ structureMorphism W' = structureMorphism W)
    (r b s t c : A)
    (hx : affineChartRingHomOfOriginPreservingIso W W' e hO (affineX W') =
      algebraMap A (AffineCoordinateRing W) r +
        algebraMap A (AffineCoordinateRing W) b * affineX W)
    (hy : affineChartRingHomOfOriginPreservingIso W W' e hO (affineY W') =
      algebraMap A (AffineCoordinateRing W) s +
        algebraMap A (AffineCoordinateRing W) t * affineX W +
        algebraMap A (AffineCoordinateRing W) c * affineY W) :
    IsUnit b ∧ IsUnit c := by
  obtain ⟨r', b', s', t', c', hx', hy'⟩ :=
    affineChartRingHomOfOriginPreservingIso_coordinates W' W e.symm
      (originPreservingIso_inv W W' e hO)
  have hzX : (0 : AffineCoordinateRing W) * affineX W = 0 := zero_mul (affineX W)
  have hzY : (0 : AffineCoordinateRing W) * affineY W = 0 := zero_mul (affineY W)
  have h1X : (1 : AffineCoordinateRing W) * affineX W = affineX W := one_mul (affineX W)
  have h1Y : (1 : AffineCoordinateRing W) * affineY W = affineY W := one_mul (affineY W)
  have hX := congrArg (affineChartRingHomOfOriginPreservingIso W W' e hO) hx'
  rw [affineChartRingHomOfOriginPreservingIso_inverse_apply W W' e hO (affineX W)] at hX
  have hX' := hX.trans (ringHom_eval_linear_over
    (algebraMap A (AffineCoordinateRing W')) (algebraMap A (AffineCoordinateRing W))
    (affineChartRingHomOfOriginPreservingIso W W' e hO)
    (affineChartRingHomOfOriginPreservingIso_base W W' e hO he) (affineX W') r' b')
  rw [hx] at hX'
  have hxNorm := (hX'.trans (ringHom_linear_substitute
    (algebraMap A (AffineCoordinateRing W)) (affineX W) r b r' b')).symm
  have hbx : b' * b = 1 :=
    (affineLinearCoordinates_injective W (r' + b' * r) (b' * b) 0 0 1 0 (by
      simpa only [map_zero, map_one, hzY, h1X, zero_add, add_zero] using! hxNorm)).2.1
  have hY := congrArg (affineChartRingHomOfOriginPreservingIso W W' e hO) hy'
  rw [affineChartRingHomOfOriginPreservingIso_inverse_apply W W' e hO (affineY W)] at hY
  have hY' := hY.trans (ringHom_eval_triangular_over
    (algebraMap A (AffineCoordinateRing W')) (algebraMap A (AffineCoordinateRing W))
    (affineChartRingHomOfOriginPreservingIso W W' e hO)
    (affineChartRingHomOfOriginPreservingIso_base W W' e hO he)
    (affineX W') (affineY W') s' t' c')
  rw [hx, hy] at hY'
  have hyNorm := (hY'.trans (ringHom_triangular_substitute
    (algebraMap A (AffineCoordinateRing W)) (affineX W) (affineY W)
    r b s t c s' t' c')).symm
  have hcy : c' * c = 1 :=
    (affineLinearCoordinates_injective W (s' + t' * r + c' * s)
      (t' * b + c' * t) (c' * c) 0 0 1 (by
        simpa only [map_zero, map_one, hzX, h1Y, zero_add, add_zero] using! hyNorm)).2.2
  exact ⟨IsUnit.of_mul_eq_one_right b' hbx, IsUnit.of_mul_eq_one_right c' hcy⟩

/-- The actual over-base origin-preserving isomorphism produces triangular
coordinate formulas with unit diagonal coefficients. -/
theorem affineChartRingHomOfOriginPreservingIso_coordinates_units
    (e : projectiveScheme W ≅ projectiveScheme W')
    (hO : yOriginSection W ≫ e.hom = yOriginSection W')
    (he : e.hom ≫ structureMorphism W' = structureMorphism W) :
    ∃ r b s t c : A, IsUnit b ∧ IsUnit c ∧
      affineChartRingHomOfOriginPreservingIso W W' e hO (affineX W') =
        algebraMap A (AffineCoordinateRing W) r +
          algebraMap A (AffineCoordinateRing W) b * affineX W ∧
      affineChartRingHomOfOriginPreservingIso W W' e hO (affineY W') =
        algebraMap A (AffineCoordinateRing W) s +
          algebraMap A (AffineCoordinateRing W) t * affineX W +
          algebraMap A (AffineCoordinateRing W) c * affineY W := by
  obtain ⟨r, b, s, t, c, hx, hy⟩ :=
    affineChartRingHomOfOriginPreservingIso_coordinates W W' e hO
  obtain ⟨hb, hc⟩ :=
    affineChartRingHomOfOriginPreservingIso_coefficient_units W W' e hO he r b s t c hx hy
  exact ⟨r, b, s, t, c, hb, hc, hx, hy⟩

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.affineChartRingHomOfOriginPreservingIso_coefficient_units
#print axioms VasiuICM.WeierstrassCubic.affineChartRingHomOfOriginPreservingIso_coordinates_units

import RequestProject.Vasiu.WeierstrassCubicOriginIsoNeighborhoodPoleBounds

/-! # The actual affine inverse and coefficient-base compatibility

The inverse comes from the inverse original projective isomorphism. When
that original isomorphism is over the coefficient base, the actual affine
ring map fixes the original coefficient maps.

Source-only: this new module has not yet been compiler-checked.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory
universe u
variable {A : Type u} [CommRing A] (W W' : WeierstrassCurve A)

theorem affineChartRingHomOfOriginPreservingIso_inverse_comp
    (e : projectiveScheme W ≅ projectiveScheme W')
    (hO : yOriginSection W ≫ e.hom = yOriginSection W') :
    (affineChartRingHomOfOriginPreservingIso W W' e hO).comp
        (affineChartRingHomOfOriginPreservingIso W' W e.symm
          (originPreservingIso_inv W W' e hO)) = RingHom.id (AffineCoordinateRing W) := by
  have h : affineChartMapOfOriginPreservingIso W W' e hO ≫
      affineChartMapOfOriginPreservingIso W' W e.symm
        (originPreservingIso_inv W W' e hO) = 𝟙 _ :=
    (affineChartIsoOfOriginPreservingIso W W' e hO).hom_inv_id
  have hh := congrArg
    (fun φ : Spec (CommRingCat.of (AffineCoordinateRing W)) ⟶
        Spec (CommRingCat.of (AffineCoordinateRing W)) => Spec.preimage φ) h
  change Spec.preimage (affineChartMapOfOriginPreservingIso W W' e hO ≫
      affineChartMapOfOriginPreservingIso W' W e.symm
        (originPreservingIso_inv W W' e hO)) =
    Spec.preimage (𝟙 (Spec (CommRingCat.of (AffineCoordinateRing W)))) at hh
  rw [Spec.preimage_comp, Spec.preimage_id] at hh
  exact congrArg CommRingCat.Hom.hom hh

@[simp] theorem affineChartRingHomOfOriginPreservingIso_inverse_apply
    (e : projectiveScheme W ≅ projectiveScheme W')
    (hO : yOriginSection W ≫ e.hom = yOriginSection W')
    (z : AffineCoordinateRing W) :
    affineChartRingHomOfOriginPreservingIso W W' e hO
        (affineChartRingHomOfOriginPreservingIso W' W e.symm
          (originPreservingIso_inv W W' e hO) z) = z :=
  RingHom.congr_fun (affineChartRingHomOfOriginPreservingIso_inverse_comp W W' e hO) z

theorem affineChartRingHomOfOriginPreservingIso_base_comp
    (e : projectiveScheme W ≅ projectiveScheme W')
    (hO : yOriginSection W ≫ e.hom = yOriginSection W')
    (he : e.hom ≫ structureMorphism W' = structureMorphism W) :
    (affineChartRingHomOfOriginPreservingIso W W' e hO).comp
        (algebraMap A (AffineCoordinateRing W')) = algebraMap A (AffineCoordinateRing W) := by
  have h := affineChartIsoOfOriginPreservingIso_over W W' e hO he
  change affineChartMapOfOriginPreservingIso W W' e hO ≫
      Spec.map (CommRingCat.ofHom (algebraMap A (AffineCoordinateRing W'))) =
    Spec.map (CommRingCat.ofHom (algebraMap A (AffineCoordinateRing W))) at h
  rw [← affineChartRingHomOfOriginPreservingIso_spec W W' e hO, ← Spec.map_comp] at h
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)

@[simp] theorem affineChartRingHomOfOriginPreservingIso_base
    (e : projectiveScheme W ≅ projectiveScheme W')
    (hO : yOriginSection W ≫ e.hom = yOriginSection W')
    (he : e.hom ≫ structureMorphism W' = structureMorphism W) (a : A) :
    affineChartRingHomOfOriginPreservingIso W W' e hO
        (algebraMap A (AffineCoordinateRing W') a) = algebraMap A (AffineCoordinateRing W) a :=
  RingHom.congr_fun (affineChartRingHomOfOriginPreservingIso_base_comp W W' e hO he) a

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.affineChartRingHomOfOriginPreservingIso_inverse_comp
#print axioms VasiuICM.WeierstrassCubic.affineChartRingHomOfOriginPreservingIso_base_comp

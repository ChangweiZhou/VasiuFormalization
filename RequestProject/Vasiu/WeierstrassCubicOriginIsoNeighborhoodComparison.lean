import RequestProject.Vasiu.WeierstrassCubicOriginIsoNeighborhoodPunctureGeometry
import RequestProject.Vasiu.WeierstrassCubicOriginPreservingAffineRestriction

-- Mathlib v4.34: with the project-wide `respectTransparency := false`, instance search
-- here runs away; this file uses the Lean default.
set_option backward.isDefEq.respectTransparency true

/-! # Agreement with the actual affine restriction on the original puncture

Both maps into the target affine chart compose to the same original
projective isomorphism. Cancelling its affine open immersion proves that
the constructed local ring map agrees with the actual affine restriction.

Source-only: this new module has not yet been compiler-checked.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory
universe u
variable {A : Type u} [CommRing A] (W W' : WeierstrassCurve A)

/-- The actual affine restriction determines this contravariant ring map. -/
def affineChartRingHomOfOriginPreservingIso
    (e : projectiveScheme W ≅ projectiveScheme W')
    (hO : yOriginSection W ≫ e.hom = yOriginSection W') :
    AffineCoordinateRing W' →+* AffineCoordinateRing W :=
  (Spec.preimage (affineChartMapOfOriginPreservingIso W W' e hO)).hom

@[simp] theorem affineChartRingHomOfOriginPreservingIso_spec
    (e : projectiveScheme W ≅ projectiveScheme W')
    (hO : yOriginSection W ≫ e.hom = yOriginSection W') :
    Spec.map (CommRingCat.ofHom (affineChartRingHomOfOriginPreservingIso W W' e hO)) =
      affineChartMapOfOriginPreservingIso W W' e hO :=
  Spec.map_preimage _

/-- The actual geometric restrictions agree on the common localized puncture. -/
theorem originIsoPuncturedMap_affine_spec
    (e : projectiveScheme W ≅ projectiveScheme W')
    (hO : yOriginSection W ≫ e.hom = yOriginSection W')
    (s : OriginParameterRing W)
    (f : OriginParameterRing W' →+* OriginNeighborhoodRing W s)
    (hgeom : Spec.map (CommRingCat.ofHom f) ≫ originParameterInclusion W' =
      originNeighborhoodInclusion W s ≫ e.hom)
    (a : (OriginNeighborhoodRing W s)ˣ)
    (ha : f (originParameterU W') = originNeighborhoodParameter W s * a) :
    Spec.map (CommRingCat.ofHom (originIsoPuncturedMap W W' s f a ha)) ≫
        Spec.map (CommRingCat.ofHom (puncturedOriginAffine W')) =
      Spec.map (CommRingCat.ofHom (originPuncturedNeighborhoodMap W s)) ≫
        Spec.map (CommRingCat.ofHom (puncturedOriginAffine W)) ≫
          affineChartMapOfOriginPreservingIso W W' e hO := by
  apply (cancel_mono (affineChartInclusion W')).mp
  calc
    (Spec.map (CommRingCat.ofHom (originIsoPuncturedMap W W' s f a ha)) ≫
        Spec.map (CommRingCat.ofHom (puncturedOriginAffine W'))) ≫ affineChartInclusion W' =
      Spec.map (CommRingCat.ofHom (originIsoPuncturedMap W W' s f a ha)) ≫
        Spec.map (CommRingCat.ofHom (puncturedOriginMap W')) ≫ originParameterInclusion W' := by
          rw [Category.assoc, ← puncturedOriginMap_parameterInclusion W']
    _ = Spec.map (CommRingCat.ofHom (originNeighborhoodPuncture W s)) ≫
        Spec.map (CommRingCat.ofHom f) ≫ originParameterInclusion W' := by
          rw [← Category.assoc,
            originIsoPuncturedMap_spec_parameter W W' s f a ha, Category.assoc]
    _ = Spec.map (CommRingCat.ofHom (originNeighborhoodPuncture W s)) ≫
        originNeighborhoodInclusion W s ≫ e.hom := by rw [hgeom]
    _ = Spec.map (CommRingCat.ofHom (originPuncturedNeighborhoodMap W s)) ≫
        Spec.map (CommRingCat.ofHom (puncturedOriginAffine W)) ≫
          affineChartInclusion W ≫ e.hom := by
            rw [← Category.assoc, originNeighborhoodPuncture_projective W s]
            simp only [Category.assoc]
    _ = (Spec.map (CommRingCat.ofHom (originPuncturedNeighborhoodMap W s)) ≫
        Spec.map (CommRingCat.ofHom (puncturedOriginAffine W)) ≫
          affineChartMapOfOriginPreservingIso W W' e hO) ≫ affineChartInclusion W' := by
            simp only [Category.assoc,
              affineChartMapOfOriginPreservingIso_inclusion W W' e hO]

/-- Equality of the actual affine and local pullbacks as ring maps. -/
theorem originIsoPuncturedMap_affine_comp
    (e : projectiveScheme W ≅ projectiveScheme W')
    (hO : yOriginSection W ≫ e.hom = yOriginSection W')
    (s : OriginParameterRing W)
    (f : OriginParameterRing W' →+* OriginNeighborhoodRing W s)
    (hgeom : Spec.map (CommRingCat.ofHom f) ≫ originParameterInclusion W' =
      originNeighborhoodInclusion W s ≫ e.hom)
    (a : (OriginNeighborhoodRing W s)ˣ)
    (ha : f (originParameterU W') = originNeighborhoodParameter W s * a) :
    (originIsoPuncturedMap W W' s f a ha).comp (puncturedOriginAffine W') =
      (originPuncturedNeighborhoodMap W s).comp ((puncturedOriginAffine W).comp
        (affineChartRingHomOfOriginPreservingIso W W' e hO)) := by
  have h := originIsoPuncturedMap_affine_spec W W' e hO s f hgeom a ha
  rw [← affineChartRingHomOfOriginPreservingIso_spec W W' e hO] at h
  simp only [← Spec.map_comp] at h
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.originIsoPuncturedMap_affine_spec
#print axioms VasiuICM.WeierstrassCubic.originIsoPuncturedMap_affine_comp

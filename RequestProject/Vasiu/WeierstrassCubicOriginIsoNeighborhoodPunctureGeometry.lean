import RequestProject.Vasiu.WeierstrassCubicOriginIsoNeighborhoodPuncture
import RequestProject.Vasiu.WeierstrassCubicOriginPoleGeometry

/-! # The localized puncture uses the original projective inclusions

These identities connect the actual parameter localizations to the actual
affine chart through the previously proved homogeneous Y/Z transition.

Source-only: this new module has not yet been compiler-checked.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory
universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

/-- The original punctured parameter chart and affine chart have the same
constructed map into the original projective cubic. -/
@[reassoc] theorem puncturedOriginMap_parameterInclusion :
    Spec.map (CommRingCat.ofHom (puncturedOriginMap W)) ≫ originParameterInclusion W =
      Spec.map (CommRingCat.ofHom (puncturedOriginAffine W)) ≫ affineChartInclusion W := by
  rw [originParameterInclusion, ← Category.assoc, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom (puncturedOriginYMap W)) ≫ inputYChartInclusion W = _
  exact puncturedOriginAffine_projective W

/-- The two orders of localization induce the same actual projective map. -/
@[reassoc] theorem originNeighborhoodPuncture_projective (s : OriginParameterRing W) :
    Spec.map (CommRingCat.ofHom (originNeighborhoodPuncture W s)) ≫
        originNeighborhoodInclusion W s =
      Spec.map (CommRingCat.ofHom (originPuncturedNeighborhoodMap W s)) ≫
        Spec.map (CommRingCat.ofHom (puncturedOriginAffine W)) ≫ affineChartInclusion W := by
  have hcomp : (originNeighborhoodPuncture W s).comp
        (algebraMap (OriginParameterRing W) (OriginNeighborhoodRing W s)) =
      (originPuncturedNeighborhoodMap W s).comp (puncturedOriginMap W) :=
    RingHom.ext (originNeighborhoodPuncture_map W s)
  have hspec : Spec.map (CommRingCat.ofHom (originNeighborhoodPuncture W s)) ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap (OriginParameterRing W) (OriginNeighborhoodRing W s))) =
      Spec.map (CommRingCat.ofHom (originPuncturedNeighborhoodMap W s)) ≫
        Spec.map (CommRingCat.ofHom (puncturedOriginMap W)) := by
    simp only [← Spec.map_comp]
    change Spec.map (CommRingCat.ofHom ((originNeighborhoodPuncture W s).comp
        (algebraMap (OriginParameterRing W) (OriginNeighborhoodRing W s)))) =
      Spec.map (CommRingCat.ofHom
        ((originPuncturedNeighborhoodMap W s).comp (puncturedOriginMap W)))
    rw [hcomp]
  change Spec.map (CommRingCat.ofHom (originNeighborhoodPuncture W s)) ≫
      (Spec.map (CommRingCat.ofHom
        (algebraMap (OriginParameterRing W) (OriginNeighborhoodRing W s))) ≫
          originParameterInclusion W) = _
  rw [← Category.assoc, hspec, Category.assoc]
  exact congrArg
    (fun v : Spec (CommRingCat.of (PuncturedOriginRing W)) ⟶ projectiveScheme W =>
      Spec.map (CommRingCat.ofHom (originPuncturedNeighborhoodMap W s)) ≫ v)
    (puncturedOriginMap_parameterInclusion W)

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.puncturedOriginMap_parameterInclusion
#print axioms VasiuICM.WeierstrassCubic.originNeighborhoodPuncture_projective

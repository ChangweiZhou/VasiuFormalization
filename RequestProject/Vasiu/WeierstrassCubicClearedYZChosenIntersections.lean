import RequestProject.Vasiu.WeierstrassCubicClearedYZSecantChosenPushout
import RequestProject.Vasiu.WeierstrassCubicClearedYZTangentChosenPushout
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Mono

/-! # The actual cleared Y/Z chart intersections

Apply `Scheme.Spec` to the two chosen-localization ring pushouts. The resulting
affine pullbacks remain pullbacks after composition with the common open
immersion into the original cubic's relative square. Thus each actual overlap
has the intersection universal property for its two named chart inclusions.

The base ring is arbitrary. These are two chart-intersection statements;
coverage, gluing, and a global addition law are not asserted.
-/

noncomputable section

namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory Limits

universe u

variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

/-- The actual cleared secant Y/Z overlap is the pullback of its two
localization maps into the affine-pair spectrum. -/
theorem clearedSecantYZOverlap_isPullback_affine :
    IsPullback (clearedSecantYZOverlapToY W) (clearedSecantYZOverlapToSecant W)
      (Spec.map (CommRingCat.ofHom
        (algebraMap (SecantPairRing W) (ClearedSecantYRing W))))
      (Spec.map (CommRingCat.ofHom
        (algebraMap (SecantPairRing W) (SecantRing W)))) := by
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (clearedSecantYZOverlap_isPushout W)

/-- The actual cleared tangent Y/Z overlap is the pullback of its two
localization maps into the affine-pair spectrum. -/
theorem clearedTangentYZOverlap_isPullback_affine :
    IsPullback (clearedTangentYZOverlapToY W) (clearedTangentYZOverlapToTangent W)
      (Spec.map (CommRingCat.ofHom
        (algebraMap (SecantPairRing W) (ClearedTangentYRing W))))
      (Spec.map (CommRingCat.ofHom
        (algebraMap (SecantPairRing W) (TangentNeighborhoodRing W)))) := by
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (clearedTangentYZOverlap_isPushout W)

/- The accepted chart inclusions use separate private names for this same
common open immersion. Its body agrees with each of those definitions. -/
private def clearedYZChosenAffinePairInclusion :
    pullback (Spec.map (CommRingCat.ofHom (algebraMap A (AffineCoordinateRing W))))
        (Spec.map (CommRingCat.ofHom (algebraMap A (AffineCoordinateRing W)))) ⟶
      pullback (structureMorphism W) (structureMorphism W) :=
  pullback.map _ _ _ _ (affineChartInclusion W) (affineChartInclusion W)
    (𝟙 (Spec (CommRingCat.of A)))
    (by simpa only [Category.comp_id] using! (affineChartInclusion_over W).symm)
    (by simpa only [Category.comp_id] using! (affineChartInclusion_over W).symm)

private instance clearedYZChosenAffinePairInclusion_isOpenImmersion :
    IsOpenImmersion (clearedYZChosenAffinePairInclusion W) := by
  dsimp only [clearedYZChosenAffinePairInclusion]
  infer_instance

private def clearedYZChosenAffineSquareInclusion :
    Spec (CommRingCat.of (SecantPairRing W)) ⟶
      pullback (structureMorphism W) (structureMorphism W) :=
  (pullbackSpecIso A (AffineCoordinateRing W) (AffineCoordinateRing W)).inv ≫
    clearedYZChosenAffinePairInclusion W

private instance clearedYZChosenAffineSquareInclusion_isOpenImmersion :
    IsOpenImmersion (clearedYZChosenAffineSquareInclusion W) := by
  dsimp only [clearedYZChosenAffineSquareInclusion]
  infer_instance

/-- The actual cleared secant overlap is the intersection of the named
cleared Y and secant opens in the original cubic's relative square. -/
theorem clearedSecantYZOverlap_isPullback :
    IsPullback (clearedSecantYZOverlapToY W) (clearedSecantYZOverlapToSecant W)
      (clearedSecantYOpenInclusion W) (secantOpenInclusion W) := by
  have h := clearedSecantYZOverlap_isPullback_affine W
  change IsPullback (clearedSecantYZOverlapToY W) (clearedSecantYZOverlapToSecant W)
    (Spec.map (CommRingCat.ofHom
      (algebraMap (SecantPairRing W) (ClearedSecantYRing W))) ≫
        clearedYZChosenAffineSquareInclusion W)
    (Spec.map (CommRingCat.ofHom
      (algebraMap (SecantPairRing W) (SecantRing W))) ≫
        clearedYZChosenAffineSquareInclusion W)
  exact IsPullback.of_isLimit
    (PullbackCone.isLimitOfCompMono _ _
      (clearedYZChosenAffineSquareInclusion W) h.cone h.isLimit)

/-- The actual cleared tangent overlap is the intersection of the named
cleared Y and tangent-neighborhood opens in the cubic's relative square. -/
theorem clearedTangentYZOverlap_isPullback :
    IsPullback (clearedTangentYZOverlapToY W) (clearedTangentYZOverlapToTangent W)
      (clearedTangentYOpenInclusion W) (tangentNeighborhoodOpenInclusion W) := by
  have h := clearedTangentYZOverlap_isPullback_affine W
  change IsPullback (clearedTangentYZOverlapToY W) (clearedTangentYZOverlapToTangent W)
    (Spec.map (CommRingCat.ofHom
      (algebraMap (SecantPairRing W) (ClearedTangentYRing W))) ≫
        clearedYZChosenAffineSquareInclusion W)
    (Spec.map (CommRingCat.ofHom
      (algebraMap (SecantPairRing W) (TangentNeighborhoodRing W))) ≫
        clearedYZChosenAffineSquareInclusion W)
  exact IsPullback.of_isLimit
    (PullbackCone.isLimitOfCompMono _ _
      (clearedYZChosenAffineSquareInclusion W) h.cone h.isLimit)

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.clearedSecantYZOverlap_isPullback_affine
#print axioms VasiuICM.WeierstrassCubic.clearedTangentYZOverlap_isPullback_affine
#print axioms VasiuICM.WeierstrassCubic.clearedSecantYZOverlap_isPullback
#print axioms VasiuICM.WeierstrassCubic.clearedTangentYZOverlap_isPullback

import RequestProject.Vasiu.WeierstrassCubicClearedMixedAgreement
import RequestProject.Vasiu.LocalizationAwayChosenProductPushout
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Mono

/-! # The actual mixed cleared Y/Z chart intersections

The named restrictions from the two mixed product localizations are ring
pushouts. Their spectra give affine pullbacks. Composing with the common
open immersion proves the actual intersection universal properties for the
named chart inclusions in the original cubic's relative square.

These statements do not assert coverage or a glued global addition law.
-/

noncomputable section

namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory Limits

universe u

/-- Keep localization inference abstract while retaining the actual supplied maps. -/
private theorem mixedChosenProduct_isPushout
    {B : Type u} [CommRing B] (x y : B)
    (ix : Localization.Away x →+* Localization.Away (x * y))
    (iy : Localization.Away y →+* Localization.Away (x * y))
    (hix : ∀ r : B, ix (algebraMap B (Localization.Away x) r) =
      algebraMap B (Localization.Away (x * y)) r)
    (hiy : ∀ r : B, iy (algebraMap B (Localization.Away y) r) =
      algebraMap B (Localization.Away (x * y)) r) :
    IsPushout
      (CommRingCat.ofHom (algebraMap B (Localization.Away x)))
      (CommRingCat.ofHom (algebraMap B (Localization.Away y)))
      (CommRingCat.ofHom ix) (CommRingCat.ofHom iy) :=
  chosenLocalizationAwayProduct_isPushout
    (R := B) (Sx := Localization.Away x) (Sy := Localization.Away y)
    (P := Localization.Away (x * y)) x y
    (locX := Localization.isLocalization) (locY := Localization.isLocalization)
    (locP := Localization.isLocalization) ix iy hix hiy

variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

/-- The named mixed restrictions form a pushout of the actual localization maps. -/
theorem clearedSecantYTangentZOverlap_isPushout :
    IsPushout
      (CommRingCat.ofHom (algebraMap (SecantPairRing W) (ClearedSecantYRing W)))
      (CommRingCat.ofHom (algebraMap (SecantPairRing W) (TangentNeighborhoodRing W)))
      (CommRingCat.ofHom (clearedSecantYTangentZOverlapFromY W))
      (CommRingCat.ofHom (clearedSecantYTangentZOverlapFromTangent W)) :=
  mixedChosenProduct_isPushout (clearedSecantCoordinates W 1) (tangentDenominator W)
    (clearedSecantYTangentZOverlapFromY W) (clearedSecantYTangentZOverlapFromTangent W)
    (clearedSecantYTangentZOverlapFromY_pair W) (clearedSecantYTangentZOverlapFromTangent_pair W)

/-- The mixed product localization is the affine intersection of its two charts. -/
theorem clearedSecantYTangentZOverlap_isPullback_affine :
    IsPullback (clearedSecantYTangentZOverlapToY W) (clearedSecantYTangentZOverlapToTangent W)
      (Spec.map (CommRingCat.ofHom
        (algebraMap (SecantPairRing W) (ClearedSecantYRing W))))
      (Spec.map (CommRingCat.ofHom
        (algebraMap (SecantPairRing W) (TangentNeighborhoodRing W)))) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (clearedSecantYTangentZOverlap_isPushout W)

/-- The mixed product localization is the affine intersection of its two charts. -/
theorem clearedTangentYSecantZOverlap_isPullback_affine :
    IsPullback (clearedTangentYSecantZOverlapToY W) (clearedTangentYSecantZOverlapToSecant W)
      (Spec.map (CommRingCat.ofHom
        (algebraMap (SecantPairRing W) (ClearedTangentYRing W))))
      (Spec.map (CommRingCat.ofHom
        (algebraMap (SecantPairRing W) (SecantRing W)))) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (clearedTangentYSecantZOverlap_isPushout W)

/- The accepted chart inclusions use private names for this same common
open immersion. Its body agrees with each of those definitions. -/
private def clearedMixedAffinePairInclusion :
    pullback (Spec.map (CommRingCat.ofHom (algebraMap A (AffineCoordinateRing W))))
        (Spec.map (CommRingCat.ofHom (algebraMap A (AffineCoordinateRing W)))) ⟶
      pullback (structureMorphism W) (structureMorphism W) :=
  pullback.map _ _ _ _ (affineChartInclusion W) (affineChartInclusion W)
    (𝟙 (Spec (CommRingCat.of A)))
    (by simpa only [Category.comp_id] using! (affineChartInclusion_over W).symm)
    (by simpa only [Category.comp_id] using! (affineChartInclusion_over W).symm)

private instance clearedMixedAffinePairInclusion_isOpenImmersion :
    IsOpenImmersion (clearedMixedAffinePairInclusion W) := by
  dsimp only [clearedMixedAffinePairInclusion]
  infer_instance

private def clearedMixedAffineSquareInclusion :
    Spec (CommRingCat.of (SecantPairRing W)) ⟶
      pullback (structureMorphism W) (structureMorphism W) :=
  (pullbackSpecIso A (AffineCoordinateRing W) (AffineCoordinateRing W)).inv ≫
    clearedMixedAffinePairInclusion W

private instance clearedMixedAffineSquareInclusion_isOpenImmersion :
    IsOpenImmersion (clearedMixedAffineSquareInclusion W) := by
  dsimp only [clearedMixedAffineSquareInclusion]
  infer_instance

/-- The mixed overlap is the actual intersection of its named open charts
in the original cubic's relative square. -/
theorem clearedSecantYTangentZOverlap_isPullback :
    IsPullback (clearedSecantYTangentZOverlapToY W) (clearedSecantYTangentZOverlapToTangent W)
      (clearedSecantYOpenInclusion W) (tangentNeighborhoodOpenInclusion W) := by
  have h := clearedSecantYTangentZOverlap_isPullback_affine W
  change IsPullback (clearedSecantYTangentZOverlapToY W) (clearedSecantYTangentZOverlapToTangent W)
    (Spec.map (CommRingCat.ofHom
      (algebraMap (SecantPairRing W) (ClearedSecantYRing W))) ≫
        clearedMixedAffineSquareInclusion W)
    (Spec.map (CommRingCat.ofHom
      (algebraMap (SecantPairRing W) (TangentNeighborhoodRing W))) ≫
        clearedMixedAffineSquareInclusion W)
  exact IsPullback.of_isLimit
    (PullbackCone.isLimitOfCompMono _ _
      (clearedMixedAffineSquareInclusion W) h.cone h.isLimit)

/-- The mixed overlap is the actual intersection of its named open charts
in the original cubic's relative square. -/
theorem clearedTangentYSecantZOverlap_isPullback :
    IsPullback (clearedTangentYSecantZOverlapToY W) (clearedTangentYSecantZOverlapToSecant W)
      (clearedTangentYOpenInclusion W) (secantOpenInclusion W) := by
  have h := clearedTangentYSecantZOverlap_isPullback_affine W
  change IsPullback (clearedTangentYSecantZOverlapToY W) (clearedTangentYSecantZOverlapToSecant W)
    (Spec.map (CommRingCat.ofHom
      (algebraMap (SecantPairRing W) (ClearedTangentYRing W))) ≫
        clearedMixedAffineSquareInclusion W)
    (Spec.map (CommRingCat.ofHom
      (algebraMap (SecantPairRing W) (SecantRing W))) ≫
        clearedMixedAffineSquareInclusion W)
  exact IsPullback.of_isLimit
    (PullbackCone.isLimitOfCompMono _ _
      (clearedMixedAffineSquareInclusion W) h.cone h.isLimit)

end VasiuICM.WeierstrassCubic

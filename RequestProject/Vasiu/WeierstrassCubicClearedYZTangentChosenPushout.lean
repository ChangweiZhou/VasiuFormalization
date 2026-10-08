import RequestProject.Vasiu.WeierstrassCubicClearedYZAgreement
import RequestProject.Vasiu.LocalizationAwayChosenProductPushout

/-! # The chosen-localization tangent pushout

The two base-map equations concern the actual named restriction maps.
The pushout conclusion uses the actual chosen ring aliases and named maps.
-/

noncomputable section

namespace VasiuICM.WeierstrassCubic

open CategoryTheory Limits

universe u

variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

/-- The actual restriction from the cleared tangent Y ring preserves the
image of each element of the affine-pair ring. -/
theorem clearedTangentYZOverlapFromY_base (r : SecantPairRing W) :
    clearedTangentYZOverlapFromY W
        (algebraMap (SecantPairRing W) (ClearedTangentYRing W) r) =
      algebraMap (SecantPairRing W) (ClearedTangentYZOverlapRing W) r := by
  exact clearedTangentYZOverlapFromY_pair W r

/-- The actual restriction from the tangent-neighborhood ring preserves the
image of each element of the affine-pair ring. -/
theorem clearedTangentYZOverlapFromTangent_base (r : SecantPairRing W) :
    clearedTangentYZOverlapFromTangent W
        (algebraMap (SecantPairRing W) (TangentNeighborhoodRing W) r) =
      algebraMap (SecantPairRing W) (ClearedTangentYZOverlapRing W) r := by
  exact clearedTangentYZOverlapFromTangent_pair W r

/-- The actual cleared tangent Y/Z restriction maps form a ring pushout. -/
theorem clearedTangentYZOverlap_isPushout :
    IsPushout
      (CommRingCat.ofHom (algebraMap (SecantPairRing W) (ClearedTangentYRing W)))
      (CommRingCat.ofHom (algebraMap (SecantPairRing W) (TangentNeighborhoodRing W)))
      (CommRingCat.ofHom (clearedTangentYZOverlapFromY W))
      (CommRingCat.ofHom (clearedTangentYZOverlapFromTangent W)) := by
  exact clearedOverlap_isPushout W (clearedTangentCoordinates W) (tangentDenominator W)

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.clearedTangentYZOverlapFromY_base
#print axioms VasiuICM.WeierstrassCubic.clearedTangentYZOverlapFromTangent_base
#print axioms VasiuICM.WeierstrassCubic.clearedTangentYZOverlap_isPushout

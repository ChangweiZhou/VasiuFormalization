import RequestProject.Vasiu.WeierstrassCubicClearedYZAgreement
import RequestProject.Vasiu.LocalizationAwayChosenProductPushout

/-! # The chosen-localization secant pushout

The two base-map equations concern the actual named restriction maps.
The pushout conclusion uses the actual chosen ring aliases and named maps.
-/

noncomputable section

namespace VasiuICM.WeierstrassCubic

open CategoryTheory Limits

universe u

variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

/-- The actual restriction from the cleared secant Y ring preserves the
image of each element of the affine-pair ring. -/
theorem clearedSecantYZOverlapFromY_base (r : SecantPairRing W) :
    clearedSecantYZOverlapFromY W
        (algebraMap (SecantPairRing W) (ClearedSecantYRing W) r) =
      algebraMap (SecantPairRing W) (ClearedSecantYZOverlapRing W) r := by
  exact clearedSecantYZOverlapFromY_pair W r

/-- The actual restriction from the secant ring preserves the
image of each element of the affine-pair ring. -/
theorem clearedSecantYZOverlapFromSecant_base (r : SecantPairRing W) :
    clearedSecantYZOverlapFromSecant W
        (algebraMap (SecantPairRing W) (SecantRing W) r) =
      algebraMap (SecantPairRing W) (ClearedSecantYZOverlapRing W) r := by
  exact clearedSecantYZOverlapFromSecant_pair W r

/-- The actual cleared secant Y/Z restriction maps form a ring pushout. -/
theorem clearedSecantYZOverlap_isPushout :
    IsPushout
      (CommRingCat.ofHom (algebraMap (SecantPairRing W) (ClearedSecantYRing W)))
      (CommRingCat.ofHom (algebraMap (SecantPairRing W) (SecantRing W)))
      (CommRingCat.ofHom (clearedSecantYZOverlapFromY W))
      (CommRingCat.ofHom (clearedSecantYZOverlapFromSecant W)) := by
  exact clearedOverlap_isPushout W (clearedSecantCoordinates W) (secantDifference W)

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.clearedSecantYZOverlapFromY_base
#print axioms VasiuICM.WeierstrassCubic.clearedSecantYZOverlapFromSecant_base
#print axioms VasiuICM.WeierstrassCubic.clearedSecantYZOverlap_isPushout

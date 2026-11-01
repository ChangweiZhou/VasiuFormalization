import RequestProject.Vasiu.ActualLocalizedTripleDuplicateAway

set_option autoImplicit false
noncomputable section
attribute [local instance 2000] Algebra.toSMul
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]
local instance ActualLocalizedTripleAmbientPullback_tailAlgebra (i : ThreeDivisibleUnitDrinfeldLevel R) (j : Under i) :
    Algebra (actualStageRing R i) (actualStageRing R j.right) := actualStageTailAlgebra R i j
variable (i : ThreeDivisibleUnitDrinfeldLevel R) (s t u : actualStageRing R i) (j : Under i)

theorem actualLocalizedStageTriple_ambient_isPushout :
    IsPushout
      (CommRingCat.ofHom (algebraMap (actualStageRing R j.right) (actualLocalizedStageRing R i (s*t) j)))
      (CommRingCat.ofHom (algebraMap (actualStageRing R j.right) (actualLocalizedStageRing R i (s*u) j)))
      (CommRingCat.ofHom (actualLocalizedStagePair12ToTriple R i s t u j))
      (CommRingCat.ofHom (actualLocalizedStagePair13ToTriple R i s t u j)) := by
  letI := actualLocalizedStageTriple_duplicate_away R i s t u j
  exact WeierstrassCubic.chosenLocalizationAwayProduct_isPushout
    (algebraMap (actualStageRing R i) (actualStageRing R j.right) (s*t))
    (algebraMap (actualStageRing R i) (actualStageRing R j.right) (s*u))
    _ _ (actualLocalizedStagePair12ToTriple_numerator R i s t u j)
    (actualLocalizedStagePair13ToTriple_numerator R i s t u j)

theorem actualLocalizedStageTriple_ambient_isPullback :
    IsPullback
      (Spec.map (CommRingCat.ofHom (actualLocalizedStagePair12ToTriple R i s t u j)))
      (Spec.map (CommRingCat.ofHom (actualLocalizedStagePair13ToTriple R i s t u j)))
      (Spec.map (CommRingCat.ofHom (algebraMap (actualStageRing R j.right) (actualLocalizedStageRing R i (s*t) j))))
      (Spec.map (CommRingCat.ofHom (algebraMap (actualStageRing R j.right) (actualLocalizedStageRing R i (s*u) j)))) :=
  isPullback_SpecMap_of_isPushout _ _ _ _
    (actualLocalizedStageTriple_ambient_isPushout R i s t u j)

end VasiuICM.StandardModularUniversalProjectiveCurve

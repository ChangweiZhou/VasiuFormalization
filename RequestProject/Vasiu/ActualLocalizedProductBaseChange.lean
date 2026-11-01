import RequestProject.Vasiu.ActualLocalizedProductLegs
import RequestProject.Vasiu.ActualLocalizedScalarTowers

/- Focused construction. Canonical product-localization base-change identities.
The overlap and full overlap are the chosen actual rings from ProductLegs. -/
set_option autoImplicit false
noncomputable section
attribute [local instance 2000] Algebra.toSMul
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]
local instance twoPatchSquareFullAlgebra (a : ThreeDivisibleUnitDrinfeldLevel R) :
    Algebra (actualStageRing R a) (originalPrescribedDrinfeldLimitRing R) := actualStageFullAlgebra R a
local instance twoPatchSquareTailAlgebra (a : ThreeDivisibleUnitDrinfeldLevel R) (b : Under a) :
    Algebra (actualStageRing R a) (actualStageRing R b.right) := actualStageTailAlgebra R a b
variable (i : ThreeDivisibleUnitDrinfeldLevel R) (s t : actualStageRing R i) (j : Under i)

/-- This is the actual full square for the product element, not a supplied square. -/
theorem actualLocalizedProductFull_isPushout :
    IsPushout (CommRingCat.ofHom (originalPrescribedLevelToLimitRing R j.right))
      (CommRingCat.ofHom (algebraMap (actualStageRing R j.right) (actualLocalizedStageRing R i (s*t) j)))
      (CommRingCat.ofHom (algebraMap (originalPrescribedDrinfeldLimitRing R) (actualLocalizedFullRing R i (s*t))))
      (CommRingCat.ofHom (actualLocalizedStageToFull R i (s*t) j)) := by
  let u := algebraMap (actualStageRing R i) (actualStageRing R j.right) (s*t)
  let f : actualStageRing R j.right →+* originalPrescribedDrinfeldLimitRing R :=
    algebraMap (actualStageRing R j.right) (originalPrescribedDrinfeldLimitRing R)
  letI := actualLocalizedFull_rebasedAway R i (s*t) j
  letI : IsLocalization ((Submonoid.powers u).map f) (actualLocalizedFullRing R i (s*t)) := by
    rw [Submonoid.map_powers]
    infer_instance
  exact CommRingCat.isPushout_of_isLocalization f (actualLocalizedStageToFull R i (s*t) j)
    (RingHom.ext (actualLocalizedStageToFull_numerator R i (s*t) j)) (Submonoid.powers u)

theorem actualLocalizedProductFull_isPullback :
    IsPullback
      (Spec.map (CommRingCat.ofHom (algebraMap (originalPrescribedDrinfeldLimitRing R) (actualLocalizedFullRing R i (s*t)))))
      (Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i (s*t) j)))
      (Spec.map (CommRingCat.ofHom (originalPrescribedLevelToLimitRing R j.right)))
      (Spec.map (CommRingCat.ofHom (algebraMap (actualStageRing R j.right) (actualLocalizedStageRing R i (s*t) j)))) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (actualLocalizedProductFull_isPushout R i s t j)

/-- Exact product-overlap object over the common original stage. -/
def actualLocalizedStageProductIso :
    Spec (.of (actualLocalizedStageRing R i (s*t) j)) ≅
      pullback
        (Spec.map (CommRingCat.ofHom (algebraMap (actualStageRing R j.right) (actualLocalizedStageRing R i s j))))
        (Spec.map (CommRingCat.ofHom (algebraMap (actualStageRing R j.right) (actualLocalizedStageRing R i t j)))) :=
  (actualLocalizedStageProduct_isPullback R i s t j).isoPullback

@[reassoc] theorem actualLocalizedStageProductIso_fst :
    (actualLocalizedStageProductIso R i s t j).hom ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (actualLocalizedStageProductLeft R i s t j)) :=
  IsPullback.isoPullback_hom_fst _
@[reassoc] theorem actualLocalizedStageProductIso_snd :
    (actualLocalizedStageProductIso R i s t j).hom ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (actualLocalizedStageProductRight R i s t j)) :=
  IsPullback.isoPullback_hom_snd _

/-- The full overlap retains the ORIGINAL full product localization. -/
def actualLocalizedFullProductIso :
    Spec (.of (actualLocalizedFullRing R i (s*t))) ≅
      pullback
        (Spec.map (CommRingCat.ofHom (algebraMap (originalPrescribedDrinfeldLimitRing R) (actualLocalizedFullRing R i s))))
        (Spec.map (CommRingCat.ofHom (algebraMap (originalPrescribedDrinfeldLimitRing R) (actualLocalizedFullRing R i t)))) :=
  (actualLocalizedFullProduct_isPullback R i s t).isoPullback

@[reassoc] theorem actualLocalizedFullProductIso_fst :
    (actualLocalizedFullProductIso R i s t).hom ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i s t)) :=
  IsPullback.isoPullback_hom_fst _
@[reassoc] theorem actualLocalizedFullProductIso_snd :
    (actualLocalizedFullProductIso R i s t).hom ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i s t)) :=
  IsPullback.isoPullback_hom_snd _
end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualLocalizedProductFull_isPullback
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualLocalizedStageProductIso
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualLocalizedFullProductIso

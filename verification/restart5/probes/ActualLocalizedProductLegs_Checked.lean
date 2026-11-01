import RequestProject.Vasiu.ActualLocalizedTailComparison
import RequestProject.Vasiu.LocalizationAwayChosenProductPushout
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.Algebra.Category.Ring.Constructions

/- Focused two-patch construction. Two principal patches at one actual original stage.
Every overlap is the chosen localization at s*t, and the full overlap is the
SAME original full localization at the image of s*t. -/
set_option autoImplicit false
noncomputable section
attribute [local instance 2000] Algebra.toSMul
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]
local instance twoPatchFullAlgebra (a : ThreeDivisibleUnitDrinfeldLevel R) :
    Algebra (actualStageRing R a) (originalPrescribedDrinfeldLimitRing R) := actualStageFullAlgebra R a
local instance twoPatchTailAlgebra (a : ThreeDivisibleUnitDrinfeldLevel R) (b : Under a) :
    Algebra (actualStageRing R a) (actualStageRing R b.right) := actualStageTailAlgebra R a b
variable (i : ThreeDivisibleUnitDrinfeldLevel R) (s t : actualStageRing R i) (j : Under i)

theorem actualLocalizedStageProduct_away :
    IsLocalization.Away
      (algebraMap (actualStageRing R i) (actualStageRing R j.right) s *
       algebraMap (actualStageRing R i) (actualStageRing R j.right) t)
      (actualLocalizedStageRing R i (s*t) j) := by
  rw [← map_mul]
  infer_instance

theorem actualLocalizedFullProduct_away :
    IsLocalization.Away
      (algebraMap (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) s *
       algebraMap (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) t)
      (actualLocalizedFullRing R i (s*t)) := by
  rw [← map_mul]
  infer_instance

def actualLocalizedStageProductLeft :
    actualLocalizedStageRing R i s j →+* actualLocalizedStageRing R i (s*t) j := by
  letI := actualLocalizedStageProduct_away R i s t j
  exact IsLocalization.Away.awayToAwayRight
    (algebraMap (actualStageRing R i) (actualStageRing R j.right) s)
    (algebraMap (actualStageRing R i) (actualStageRing R j.right) t)

def actualLocalizedStageProductRight :
    actualLocalizedStageRing R i t j →+* actualLocalizedStageRing R i (s*t) j := by
  letI := actualLocalizedStageProduct_away R i s t j
  exact IsLocalization.Away.awayToAwayLeft
    (algebraMap (actualStageRing R i) (actualStageRing R j.right) t)
    (algebraMap (actualStageRing R i) (actualStageRing R j.right) s)

def actualLocalizedFullProductLeft :
    actualLocalizedFullRing R i s →+* actualLocalizedFullRing R i (s*t) := by
  letI := actualLocalizedFullProduct_away R i s t
  exact IsLocalization.Away.awayToAwayRight
    (algebraMap (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) s)
    (algebraMap (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) t)

def actualLocalizedFullProductRight :
    actualLocalizedFullRing R i t →+* actualLocalizedFullRing R i (s*t) := by
  letI := actualLocalizedFullProduct_away R i s t
  exact IsLocalization.Away.awayToAwayLeft
    (algebraMap (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) t)
    (algebraMap (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) s)

@[simp] theorem actualLocalizedStageProductLeft_numerator (x : actualStageRing R j.right) :
    actualLocalizedStageProductLeft R i s t j (algebraMap _ _ x) =
      algebraMap (actualStageRing R j.right) (actualLocalizedStageRing R i (s*t) j) x := by
  letI := actualLocalizedStageProduct_away R i s t j
  exact IsLocalization.Away.awayToAwayRight_eq _ _ x
@[simp] theorem actualLocalizedStageProductRight_numerator (x : actualStageRing R j.right) :
    actualLocalizedStageProductRight R i s t j (algebraMap _ _ x) =
      algebraMap (actualStageRing R j.right) (actualLocalizedStageRing R i (s*t) j) x := by
  letI := actualLocalizedStageProduct_away R i s t j
  exact IsLocalization.Away.awayToAwayLeft_eq _ _ x
@[simp] theorem actualLocalizedFullProductLeft_numerator (x : originalPrescribedDrinfeldLimitRing R) :
    actualLocalizedFullProductLeft R i s t (algebraMap _ _ x) =
      algebraMap (originalPrescribedDrinfeldLimitRing R) (actualLocalizedFullRing R i (s*t)) x := by
  letI := actualLocalizedFullProduct_away R i s t
  exact IsLocalization.Away.awayToAwayRight_eq _ _ x
@[simp] theorem actualLocalizedFullProductRight_numerator (x : originalPrescribedDrinfeldLimitRing R) :
    actualLocalizedFullProductRight R i s t (algebraMap _ _ x) =
      algebraMap (originalPrescribedDrinfeldLimitRing R) (actualLocalizedFullRing R i (s*t)) x := by
  letI := actualLocalizedFullProduct_away R i s t
  exact IsLocalization.Away.awayToAwayLeft_eq _ _ x

/-- Actual left overlap square, to the literal original full product ring. -/
theorem actualLocalizedStageProductLeft_full :
    (actualLocalizedStageToFull R i (s*t) j).comp (actualLocalizedStageProductLeft R i s t j) =
      (actualLocalizedFullProductLeft R i s t).comp (actualLocalizedStageToFull R i s j) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers
    (algebraMap (actualStageRing R i) (actualStageRing R j.right) s))
  apply RingHom.ext
  intro x
  simp only [RingHom.comp_apply, actualLocalizedStageProductLeft_numerator,
    actualLocalizedStageToFull_numerator, actualLocalizedFullProductLeft_numerator]

theorem actualLocalizedStageProductRight_full :
    (actualLocalizedStageToFull R i (s*t) j).comp (actualLocalizedStageProductRight R i s t j) =
      (actualLocalizedFullProductRight R i s t).comp (actualLocalizedStageToFull R i t j) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers
    (algebraMap (actualStageRing R i) (actualStageRing R j.right) t))
  apply RingHom.ext
  intro x
  simp only [RingHom.comp_apply, actualLocalizedStageProductRight_numerator,
    actualLocalizedStageToFull_numerator, actualLocalizedFullProductRight_numerator]

theorem actualLocalizedStageProduct_isPushout :
    IsPushout
      (CommRingCat.ofHom (algebraMap (actualStageRing R j.right) (actualLocalizedStageRing R i s j)))
      (CommRingCat.ofHom (algebraMap (actualStageRing R j.right) (actualLocalizedStageRing R i t j)))
      (CommRingCat.ofHom (actualLocalizedStageProductLeft R i s t j))
      (CommRingCat.ofHom (actualLocalizedStageProductRight R i s t j)) := by
  letI := actualLocalizedStageProduct_away R i s t j
  exact WeierstrassCubic.chosenLocalizationAwayProduct_isPushout
    (algebraMap (actualStageRing R i) (actualStageRing R j.right) s)
    (algebraMap (actualStageRing R i) (actualStageRing R j.right) t)
    _ _ (actualLocalizedStageProductLeft_numerator R i s t j)
    (actualLocalizedStageProductRight_numerator R i s t j)

theorem actualLocalizedFullProduct_isPushout :
    IsPushout
      (CommRingCat.ofHom (algebraMap (originalPrescribedDrinfeldLimitRing R) (actualLocalizedFullRing R i s)))
      (CommRingCat.ofHom (algebraMap (originalPrescribedDrinfeldLimitRing R) (actualLocalizedFullRing R i t)))
      (CommRingCat.ofHom (actualLocalizedFullProductLeft R i s t))
      (CommRingCat.ofHom (actualLocalizedFullProductRight R i s t)) := by
  letI := actualLocalizedFullProduct_away R i s t
  exact WeierstrassCubic.chosenLocalizationAwayProduct_isPushout
    (algebraMap (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) s)
    (algebraMap (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) t)
    _ _ (actualLocalizedFullProductLeft_numerator R i s t)
    (actualLocalizedFullProductRight_numerator R i s t)

theorem actualLocalizedStageProduct_isPullback :
    IsPullback
      (Spec.map (CommRingCat.ofHom (actualLocalizedStageProductLeft R i s t j)))
      (Spec.map (CommRingCat.ofHom (actualLocalizedStageProductRight R i s t j)))
      (Spec.map (CommRingCat.ofHom (algebraMap (actualStageRing R j.right) (actualLocalizedStageRing R i s j))))
      (Spec.map (CommRingCat.ofHom (algebraMap (actualStageRing R j.right) (actualLocalizedStageRing R i t j)))) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (actualLocalizedStageProduct_isPushout R i s t j)

theorem actualLocalizedFullProduct_isPullback :
    IsPullback
      (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i s t)))
      (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i s t)))
      (Spec.map (CommRingCat.ofHom (algebraMap (originalPrescribedDrinfeldLimitRing R) (actualLocalizedFullRing R i s))))
      (Spec.map (CommRingCat.ofHom (algebraMap (originalPrescribedDrinfeldLimitRing R) (actualLocalizedFullRing R i t)))) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (actualLocalizedFullProduct_isPushout R i s t)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualLocalizedStageProductLeft_full
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualLocalizedStageProductRight_full
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualLocalizedStageProduct_isPullback
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualLocalizedFullProduct_isPullback

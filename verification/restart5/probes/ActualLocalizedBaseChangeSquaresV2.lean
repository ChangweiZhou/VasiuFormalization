import RequestProject.Vasiu.ActualLocalizedLaterFullScalars
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.Algebra.Category.Ring.Constructions

/- Localization squares for exact original stage maps and
full map. Existing localized transition maps are retained, with both legs. -/
set_option autoImplicit false
noncomputable section
attribute [local instance 2000] Algebra.toSMul
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]
local instance localizedSquareFullAlgebra (l : ThreeDivisibleUnitDrinfeldLevel R) :
    Algebra (actualStageRing R l) (originalPrescribedDrinfeldLimitRing R) := actualStageFullAlgebra R l
local instance localizedSquareTailAlgebra (l : ThreeDivisibleUnitDrinfeldLevel R) (k : Under l) :
    Algebra (actualStageRing R l) (actualStageRing R k.right) := actualStageTailAlgebra R l k
variable (i : ThreeDivisibleUnitDrinfeldLevel R) (s : actualStageRing R i)
    (j : Under i) (k : Under j.right)

theorem actualLocalizedLater_isPushout :
    IsPushout ((originalPrescribedDrinfeldRingDiagram R).map k.hom)
      (CommRingCat.ofHom (algebraMap (actualStageRing R j.right) (actualLocalizedStageRing R i s j)))
      (CommRingCat.ofHom (algebraMap (actualStageRing R k.right) (actualLocalizedLaterRing R i s j k)))
      (CommRingCat.ofHom (actualLocalizedLaterMap R i s j k)) := by
  let t := actualLocalizedRebasedElement R i s j
  let f : actualStageRing R j.right →+* actualStageRing R k.right :=
    algebraMap (actualStageRing R j.right) (actualStageRing R k.right)
  letI : IsLocalization ((Submonoid.powers t).map f) (actualLocalizedLaterRing R i s j k) := by
    rw [Submonoid.map_powers]
    infer_instance
  exact CommRingCat.isPushout_of_isLocalization f (actualLocalizedLaterMap R i s j k)
    (RingHom.ext (actualLocalizedLaterMap_numerator R i s j k)) (Submonoid.powers t)

theorem actualLocalizedLater_isPullback :
    IsPullback
      (Spec.map (CommRingCat.ofHom (algebraMap (actualStageRing R k.right) (actualLocalizedLaterRing R i s j k))))
      (Spec.map (CommRingCat.ofHom (actualLocalizedLaterMap R i s j k)))
      (Spec.map ((originalPrescribedDrinfeldRingDiagram R).map k.hom))
      (Spec.map (CommRingCat.ofHom (algebraMap (actualStageRing R j.right) (actualLocalizedStageRing R i s j)))) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (actualLocalizedLater_isPushout R i s j k)

theorem actualLocalizedLaterFull_isPushout :
    IsPushout (CommRingCat.ofHom (originalPrescribedLevelToLimitRing R k.right))
      (CommRingCat.ofHom (algebraMap (actualStageRing R k.right) (actualLocalizedLaterRing R i s j k)))
      (CommRingCat.ofHom (algebraMap (originalPrescribedDrinfeldLimitRing R) (actualLocalizedFullRing R i s)))
      (CommRingCat.ofHom (actualLocalizedLaterToFull R i s j k)) := by
  let t := algebraMap (actualStageRing R j.right) (actualStageRing R k.right)
    (actualLocalizedRebasedElement R i s j)
  let f : actualStageRing R k.right →+* originalPrescribedDrinfeldLimitRing R :=
    algebraMap (actualStageRing R k.right) (originalPrescribedDrinfeldLimitRing R)
  letI := actualLocalizedLaterFull_rebasedAway R i s j k
  letI : IsLocalization ((Submonoid.powers t).map f) (actualLocalizedFullRing R i s) := by
    rw [Submonoid.map_powers]
    infer_instance
  exact CommRingCat.isPushout_of_isLocalization f (actualLocalizedLaterToFull R i s j k)
    (RingHom.ext (actualLocalizedLaterToFull_numerator R i s j k)) (Submonoid.powers t)

theorem actualLocalizedLaterFull_isPullback :
    IsPullback
      (Spec.map (CommRingCat.ofHom (algebraMap (originalPrescribedDrinfeldLimitRing R) (actualLocalizedFullRing R i s))))
      (Spec.map (CommRingCat.ofHom (actualLocalizedLaterToFull R i s j k)))
      (Spec.map (CommRingCat.ofHom (originalPrescribedLevelToLimitRing R k.right)))
      (Spec.map (CommRingCat.ofHom (algebraMap (actualStageRing R k.right) (actualLocalizedLaterRing R i s j k)))) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (actualLocalizedLaterFull_isPushout R i s j k)
end VasiuICM.StandardModularUniversalProjectiveCurve

namespace VasiuICM
/-- Pasting adapter: any object over the localized stage has the SAME base
change whether computed over that localized base or over the original stage. -/
def localizedObjectBaseChangeIso
    {A B C D X : Scheme} (a : D ⟶ B) (b : D ⟶ C) (c : B ⟶ A) (d : C ⟶ A)
    (H : IsPullback a b c d) (p : X ⟶ C) :
    pullback p b ≅ pullback (p ≫ d) c :=
  ((IsPullback.of_hasPullback p b).paste_vert H.flip).isoPullback

@[reassoc] theorem localizedObjectBaseChangeIso_fst
    {A B C D X : Scheme} (a : D ⟶ B) (b : D ⟶ C) (c : B ⟶ A) (d : C ⟶ A)
    (H : IsPullback a b c d) (p : X ⟶ C) :
    (localizedObjectBaseChangeIso a b c d H p).hom ≫ pullback.fst _ _ = pullback.fst p b :=
  IsPullback.isoPullback_hom_fst _

@[reassoc] theorem localizedObjectBaseChangeIso_snd
    {A B C D X : Scheme} (a : D ⟶ B) (b : D ⟶ C) (c : B ⟶ A) (d : C ⟶ A)
    (H : IsPullback a b c d) (p : X ⟶ C) :
    (localizedObjectBaseChangeIso a b c d H p).hom ≫ pullback.snd _ _ = pullback.snd p b ≫ a :=
  IsPullback.isoPullback_hom_snd _
end VasiuICM
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualLocalizedLater_isPullback
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualLocalizedLaterFull_isPullback
#print axioms VasiuICM.localizedObjectBaseChangeIso

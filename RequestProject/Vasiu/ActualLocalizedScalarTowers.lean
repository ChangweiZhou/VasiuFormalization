import RequestProject.Vasiu.ActualLocalizedTailComparison
import Mathlib.RingTheory.Localization.Away.Basic

/-! Actual scalar towers for a localized tail, retaining the original full
localized ring and the actual transition maps. There is no localized-scalar
algebra structure on an unlocalized later stage. -/
set_option autoImplicit false
noncomputable section
attribute [local instance 2000] Algebra.toSMul
open CategoryTheory CategoryTheory.Limits
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]
local instance localizedScaffoldFullAlgebra (l : ThreeDivisibleUnitDrinfeldLevel R) :
    Algebra (actualStageRing R l) (originalPrescribedDrinfeldLimitRing R) :=
  actualStageFullAlgebra R l
local instance localizedScaffoldTailAlgebra (l : ThreeDivisibleUnitDrinfeldLevel R)
    (k : Under l) : Algebra (actualStageRing R l) (actualStageRing R k.right) :=
  actualStageTailAlgebra R l k
variable (i : ThreeDivisibleUnitDrinfeldLevel R) (s : actualStageRing R i) (j : Under i)

abbrev actualLocalizedRebasedElement : actualStageRing R j.right :=
  algebraMap (actualStageRing R i) (actualStageRing R j.right) s

def actualLocalizedFullStageAlgebra :
    Algebra (actualStageRing R j.right) (actualLocalizedFullRing R i s) :=
  ((algebraMap (originalPrescribedDrinfeldLimitRing R) (actualLocalizedFullRing R i s)).comp
    (originalPrescribedLevelToLimitRing R j.right)).toAlgebra

def actualLocalizedFullLocalizedAlgebra :
    Algebra (actualLocalizedStageRing R i s j) (actualLocalizedFullRing R i s) :=
  (actualLocalizedStageToFull R i s j).toAlgebra

theorem actualLocalizedFullStageTower :
    letI := actualLocalizedFullStageAlgebra R i s j
    IsScalarTower (actualStageRing R j.right) (originalPrescribedDrinfeldLimitRing R)
      (actualLocalizedFullRing R i s) := by
  letI := actualLocalizedFullStageAlgebra R i s j
  exact IsScalarTower.of_algebraMap_eq
    (R := actualStageRing R j.right) (S := originalPrescribedDrinfeldLimitRing R)
    (A := actualLocalizedFullRing R i s) (fun _ => rfl)

theorem actualLocalizedFullLocalizationTower :
    letI := actualLocalizedFullStageAlgebra R i s j
    letI := actualLocalizedFullLocalizedAlgebra R i s j
    IsScalarTower (actualStageRing R j.right) (actualLocalizedStageRing R i s j)
      (actualLocalizedFullRing R i s) := by
  letI := actualLocalizedFullStageAlgebra R i s j
  letI := actualLocalizedFullLocalizedAlgebra R i s j
  apply IsScalarTower.of_algebraMap_eq
    (R := actualStageRing R j.right) (S := actualLocalizedStageRing R i s j)
    (A := actualLocalizedFullRing R i s)
  intro x
  exact (actualLocalizedStageToFull_numerator R i s j x).symm

/-- Rebase the defining inverted element by the original cocone equality. -/
theorem actualLocalizedFull_rebasedAway :
    IsLocalization.Away
      (algebraMap (actualStageRing R j.right) (originalPrescribedDrinfeldLimitRing R)
        (actualLocalizedRebasedElement R i s j)) (actualLocalizedFullRing R i s) := by
  have h := congrArg (fun f : actualStageRing R i ⟶ originalPrescribedDrinfeldLimitRing R => f s)
    (colimit.w (originalPrescribedDrinfeldRingDiagram R) j.hom)
  change originalPrescribedLevelToLimitRing R j.right
    (((originalPrescribedDrinfeldRingDiagram R).map j.hom) s) =
      originalPrescribedLevelToLimitRing R i s at h
  change IsLocalization.Away
    (originalPrescribedLevelToLimitRing R j.right
      (((originalPrescribedDrinfeldRingDiagram R).map j.hom) s))
    (actualLocalizedFullRing R i s)
  rw [h]
  change IsLocalization.Away
    (algebraMap (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) s)
    (Localization.Away (algebraMap (actualStageRing R i)
      (originalPrescribedDrinfeldLimitRing R) s))
  infer_instance

variable (k : Under j.right)

abbrev actualLocalizedLaterRing :=
  actualLocalizedStageRing R j.right (actualLocalizedRebasedElement R i s j) k

/-- The unlocalized Rj action on the later localized ring, via the actual transition. -/
def actualLocalizedLaterBaseAlgebra :
    Algebra (actualStageRing R j.right) (actualLocalizedLaterRing R i s j k) :=
  ((algebraMap (actualStageRing R k.right) (actualLocalizedLaterRing R i s j k)).comp
    ((originalPrescribedDrinfeldRingDiagram R).map k.hom).hom).toAlgebra

/-- Localized transition from the chosen intermediate localized stage. -/
def actualLocalizedLaterMap :
    actualLocalizedStageRing R i s j →+* actualLocalizedLaterRing R i s j k :=
  IsLocalization.Away.map (R := actualStageRing R j.right) (P := actualStageRing R k.right)
    (actualLocalizedStageRing R i s j)
    (actualLocalizedLaterRing R i s j k)
    (algebraMap (actualStageRing R j.right) (actualStageRing R k.right))
    (actualLocalizedRebasedElement R i s j)

@[simp] theorem actualLocalizedLaterMap_numerator (x : actualStageRing R j.right) :
    actualLocalizedLaterMap R i s j k
      (algebraMap _ (actualLocalizedStageRing R i s j) x) =
    algebraMap (actualStageRing R k.right) (actualLocalizedLaterRing R i s j k)
      (((originalPrescribedDrinfeldRingDiagram R).map k.hom) x) := by
  change actualLocalizedLaterMap R i s j k
    (algebraMap (actualStageRing R j.right) (actualLocalizedStageRing R i s j) x) =
      algebraMap (actualStageRing R k.right) (actualLocalizedLaterRing R i s j k)
        (algebraMap (actualStageRing R j.right) (actualStageRing R k.right) x)
  simp only [actualLocalizedLaterMap, IsLocalization.Away.map, IsLocalization.map_eq]

def actualLocalizedLaterAlgebra :
    Algebra (actualLocalizedStageRing R i s j) (actualLocalizedLaterRing R i s j k) :=
  (actualLocalizedLaterMap R i s j k).toAlgebra

theorem actualLocalizedLaterTower :
    letI := actualLocalizedLaterBaseAlgebra R i s j k
    letI := actualLocalizedLaterAlgebra R i s j k
    IsScalarTower (actualStageRing R j.right) (actualLocalizedStageRing R i s j)
      (actualLocalizedLaterRing R i s j k) := by
  letI := actualLocalizedLaterBaseAlgebra R i s j k
  letI := actualLocalizedLaterAlgebra R i s j k
  apply IsScalarTower.of_algebraMap_eq
    (R := actualStageRing R j.right) (S := actualLocalizedStageRing R i s j)
    (A := actualLocalizedLaterRing R i s j k)
  intro x
  exact (actualLocalizedLaterMap_numerator R i s j k x).symm

theorem actualLocalizedLaterBaseTower :
    letI := actualLocalizedLaterBaseAlgebra R i s j k
    IsScalarTower (actualStageRing R j.right) (actualStageRing R k.right)
      (actualLocalizedLaterRing R i s j k) := by
  letI := actualLocalizedLaterBaseAlgebra R i s j k
  exact IsScalarTower.of_algebraMap_eq
    (R := actualStageRing R j.right) (S := actualStageRing R k.right)
    (A := actualLocalizedLaterRing R i s j k) (fun _ => rfl)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualLocalizedFull_rebasedAway
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualLocalizedFullLocalizationTower
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualLocalizedLaterTower

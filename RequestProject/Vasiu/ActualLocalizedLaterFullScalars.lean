import RequestProject.Vasiu.ActualLocalizedScalarTowers

/-! The later localized stage maps to the SAME original localized full ring. -/
set_option autoImplicit false
noncomputable section
attribute [local instance 2000] Algebra.toSMul
open CategoryTheory CategoryTheory.Limits
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]
local instance laterFullScaffoldFullAlgebra (l : ThreeDivisibleUnitDrinfeldLevel R) :
    Algebra (actualStageRing R l) (originalPrescribedDrinfeldLimitRing R) := actualStageFullAlgebra R l
local instance laterFullScaffoldTailAlgebra (l : ThreeDivisibleUnitDrinfeldLevel R) (k : Under l) :
    Algebra (actualStageRing R l) (actualStageRing R k.right) := actualStageTailAlgebra R l k
variable (i : ThreeDivisibleUnitDrinfeldLevel R) (s : actualStageRing R i)
    (j : Under i) (k : Under j.right)

/-- The original full localization is also away from the image at the later stage. -/
theorem actualLocalizedLaterFull_rebasedAway :
    IsLocalization.Away
      (algebraMap (actualStageRing R k.right) (originalPrescribedDrinfeldLimitRing R)
        (algebraMap (actualStageRing R j.right) (actualStageRing R k.right)
          (actualLocalizedRebasedElement R i s j))) (actualLocalizedFullRing R i s) := by
  have h := congrArg (fun f : actualStageRing R j.right ⟶ originalPrescribedDrinfeldLimitRing R =>
    f (actualLocalizedRebasedElement R i s j))
    (colimit.w (originalPrescribedDrinfeldRingDiagram R) k.hom)
  change originalPrescribedLevelToLimitRing R k.right
    (((originalPrescribedDrinfeldRingDiagram R).map k.hom) (actualLocalizedRebasedElement R i s j)) =
      originalPrescribedLevelToLimitRing R j.right (actualLocalizedRebasedElement R i s j) at h
  change IsLocalization.Away
    (originalPrescribedLevelToLimitRing R k.right
      (((originalPrescribedDrinfeldRingDiagram R).map k.hom) (actualLocalizedRebasedElement R i s j)))
    (actualLocalizedFullRing R i s)
  rw [h]
  exact actualLocalizedFull_rebasedAway R i s j

def actualLocalizedLaterToFull :
    actualLocalizedLaterRing R i s j k →+* actualLocalizedFullRing R i s := by
  letI := actualLocalizedLaterFull_rebasedAway R i s j k
  exact IsLocalization.Away.map
    (R := actualStageRing R k.right) (P := originalPrescribedDrinfeldLimitRing R)
    (actualLocalizedLaterRing R i s j k)
    (actualLocalizedFullRing R i s)
    (algebraMap (actualStageRing R k.right) (originalPrescribedDrinfeldLimitRing R))
    (algebraMap (actualStageRing R j.right) (actualStageRing R k.right)
      (actualLocalizedRebasedElement R i s j))

@[simp] theorem actualLocalizedLaterToFull_numerator (x : actualStageRing R k.right) :
    actualLocalizedLaterToFull R i s j k
      (algebraMap (actualStageRing R k.right) (actualLocalizedLaterRing R i s j k) x) =
    algebraMap (originalPrescribedDrinfeldLimitRing R) (actualLocalizedFullRing R i s)
      (originalPrescribedLevelToLimitRing R k.right x) := by
  change actualLocalizedLaterToFull R i s j k
    (algebraMap (actualStageRing R k.right) (actualLocalizedLaterRing R i s j k) x) =
      algebraMap (originalPrescribedDrinfeldLimitRing R) (actualLocalizedFullRing R i s)
        (algebraMap (actualStageRing R k.right) (originalPrescribedDrinfeldLimitRing R) x)
  simp only [actualLocalizedLaterToFull, IsLocalization.Away.map, IsLocalization.map_eq]

def actualLocalizedLaterFullBaseAlgebra :
    Algebra (actualStageRing R k.right) (actualLocalizedFullRing R i s) :=
  ((algebraMap (originalPrescribedDrinfeldLimitRing R) (actualLocalizedFullRing R i s)).comp
    (originalPrescribedLevelToLimitRing R k.right)).toAlgebra

def actualLocalizedLaterFullAlgebra :
    Algebra (actualLocalizedLaterRing R i s j k) (actualLocalizedFullRing R i s) :=
  (actualLocalizedLaterToFull R i s j k).toAlgebra

theorem actualLocalizedLaterFullBaseTower :
    letI := actualLocalizedLaterFullBaseAlgebra R i s j k
    IsScalarTower (actualStageRing R k.right) (originalPrescribedDrinfeldLimitRing R)
      (actualLocalizedFullRing R i s) := by
  letI := actualLocalizedLaterFullBaseAlgebra R i s j k
  exact IsScalarTower.of_algebraMap_eq (R := actualStageRing R k.right)
    (S := originalPrescribedDrinfeldLimitRing R) (A := actualLocalizedFullRing R i s)
    (fun _ => rfl)

theorem actualLocalizedLaterFullLocalizationTower :
    letI := actualLocalizedLaterFullBaseAlgebra R i s j k
    letI := actualLocalizedLaterFullAlgebra R i s j k
    IsScalarTower (actualStageRing R k.right) (actualLocalizedLaterRing R i s j k)
      (actualLocalizedFullRing R i s) := by
  letI := actualLocalizedLaterFullBaseAlgebra R i s j k
  letI := actualLocalizedLaterFullAlgebra R i s j k
  apply IsScalarTower.of_algebraMap_eq (R := actualStageRing R k.right)
    (S := actualLocalizedLaterRing R i s j k) (A := actualLocalizedFullRing R i s)
  intro x
  exact (actualLocalizedLaterToFull_numerator R i s j k x).symm

theorem actualLocalizedLaterFullTailTower :
    letI := actualLocalizedFullStageAlgebra R i s j
    letI := actualLocalizedLaterFullBaseAlgebra R i s j k
    IsScalarTower (actualStageRing R j.right) (actualStageRing R k.right)
      (actualLocalizedFullRing R i s) := by
  letI := actualLocalizedFullStageAlgebra R i s j
  letI := actualLocalizedLaterFullBaseAlgebra R i s j k
  apply IsScalarTower.of_algebraMap_eq (R := actualStageRing R j.right)
    (S := actualStageRing R k.right) (A := actualLocalizedFullRing R i s)
  intro x
  have h := congrArg (fun f : actualStageRing R j.right ⟶ originalPrescribedDrinfeldLimitRing R => f x)
    (colimit.w (originalPrescribedDrinfeldRingDiagram R) k.hom)
  exact congrArg (algebraMap (originalPrescribedDrinfeldLimitRing R) (actualLocalizedFullRing R i s)) h.symm

/-- The two localized stage-to-full paths agree on all elements, not only numerators. -/
theorem actualLocalizedLaterToFull_comp :
    (actualLocalizedLaterToFull R i s j k).comp (actualLocalizedLaterMap R i s j k) =
      actualLocalizedStageToFull R i s j := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (actualLocalizedRebasedElement R i s j))
  apply RingHom.ext
  intro x
  simp only [RingHom.comp_apply, actualLocalizedLaterMap_numerator,
    actualLocalizedLaterToFull_numerator, actualLocalizedStageToFull_numerator]
  have h := congrArg (fun f : actualStageRing R j.right ⟶ originalPrescribedDrinfeldLimitRing R => f x)
    (colimit.w (originalPrescribedDrinfeldRingDiagram R) k.hom)
  exact congrArg (algebraMap (originalPrescribedDrinfeldLimitRing R) (actualLocalizedFullRing R i s)) h

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualLocalizedLaterFull_rebasedAway
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualLocalizedLaterFullLocalizationTower
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualLocalizedLaterToFull_comp

import RequestProject.Vasiu.ActualLocalizedBaseChangeSquares

/- A further actual localized refinement maps to the SAME
original full localization, not a silently substituted rebased full ring. -/
set_option autoImplicit false
noncomputable section
attribute [local instance 2000] Algebra.toSMul
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]
local instance refinedFullScaffoldFullAlgebra (a : ThreeDivisibleUnitDrinfeldLevel R) :
    Algebra (actualStageRing R a) (originalPrescribedDrinfeldLimitRing R) := actualStageFullAlgebra R a
local instance refinedFullScaffoldTailAlgebra (a : ThreeDivisibleUnitDrinfeldLevel R) (b : Under a) :
    Algebra (actualStageRing R a) (actualStageRing R b.right) := actualStageTailAlgebra R a b
variable (i : ThreeDivisibleUnitDrinfeldLevel R) (s : actualStageRing R i)
    (j : Under i) (k : Under j.right) (l : Under k.right)

abbrev actualLocalizedRefinedRing :=
  actualLocalizedLaterRing R j.right (actualLocalizedRebasedElement R i s j) k l

/-- The localization element at k, retained literally when refining to l. -/
abbrev actualLocalizedRefinedElement : actualStageRing R k.right :=
  actualLocalizedRebasedElement R j.right (actualLocalizedRebasedElement R i s j) k

theorem actualLocalizedRefinedFull_rebasedAway :
    IsLocalization.Away
      (algebraMap (actualStageRing R l.right) (originalPrescribedDrinfeldLimitRing R)
        (algebraMap (actualStageRing R k.right) (actualStageRing R l.right)
          (actualLocalizedRefinedElement R i s j k))) (actualLocalizedFullRing R i s) := by
  have h := congrArg (fun f : actualStageRing R k.right ⟶ originalPrescribedDrinfeldLimitRing R =>
    f (actualLocalizedRefinedElement R i s j k))
    (colimit.w (originalPrescribedDrinfeldRingDiagram R) l.hom)
  change originalPrescribedLevelToLimitRing R l.right
    (((originalPrescribedDrinfeldRingDiagram R).map l.hom) (actualLocalizedRefinedElement R i s j k)) =
      originalPrescribedLevelToLimitRing R k.right (actualLocalizedRefinedElement R i s j k) at h
  change IsLocalization.Away
    (originalPrescribedLevelToLimitRing R l.right
      (((originalPrescribedDrinfeldRingDiagram R).map l.hom) (actualLocalizedRefinedElement R i s j k)))
    (actualLocalizedFullRing R i s)
  rw [h]
  exact actualLocalizedLaterFull_rebasedAway R i s j k

def actualLocalizedRefinedToFull :
    actualLocalizedRefinedRing R i s j k l →+* actualLocalizedFullRing R i s := by
  letI := actualLocalizedRefinedFull_rebasedAway R i s j k l
  exact IsLocalization.Away.map
    (R := actualStageRing R l.right) (P := originalPrescribedDrinfeldLimitRing R)
    (actualLocalizedRefinedRing R i s j k l) (actualLocalizedFullRing R i s)
    (algebraMap (actualStageRing R l.right) (originalPrescribedDrinfeldLimitRing R))
    (algebraMap (actualStageRing R k.right) (actualStageRing R l.right)
      (actualLocalizedRefinedElement R i s j k))

@[simp] theorem actualLocalizedRefinedToFull_numerator (x : actualStageRing R l.right) :
    actualLocalizedRefinedToFull R i s j k l
      (algebraMap (actualStageRing R l.right) (actualLocalizedRefinedRing R i s j k l) x) =
    algebraMap (originalPrescribedDrinfeldLimitRing R) (actualLocalizedFullRing R i s)
      (originalPrescribedLevelToLimitRing R l.right x) := by
  change actualLocalizedRefinedToFull R i s j k l
    (algebraMap (actualStageRing R l.right) (actualLocalizedRefinedRing R i s j k l) x) =
      algebraMap (originalPrescribedDrinfeldLimitRing R) (actualLocalizedFullRing R i s)
        (algebraMap (actualStageRing R l.right) (originalPrescribedDrinfeldLimitRing R) x)
  simp only [actualLocalizedRefinedToFull, IsLocalization.Away.map, IsLocalization.map_eq]

/-- Naturality to the original K on every element of Ck. -/
theorem actualLocalizedRefinedToFull_comp :
    (actualLocalizedRefinedToFull R i s j k l).comp
      (actualLocalizedLaterMap R j.right (actualLocalizedRebasedElement R i s j) k l) =
    actualLocalizedLaterToFull R i s j k := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (actualLocalizedRefinedElement R i s j k))
  apply RingHom.ext
  intro x
  simp only [RingHom.comp_apply, actualLocalizedLaterMap_numerator,
    actualLocalizedRefinedToFull_numerator, actualLocalizedLaterToFull_numerator]
  have h := congrArg (fun f : actualStageRing R k.right ⟶ originalPrescribedDrinfeldLimitRing R => f x)
    (colimit.w (originalPrescribedDrinfeldRingDiagram R) l.hom)
  exact congrArg (algebraMap (originalPrescribedDrinfeldLimitRing R) (actualLocalizedFullRing R i s)) h

theorem actualLocalizedRefinedFull_isPushout :
    IsPushout (CommRingCat.ofHom (originalPrescribedLevelToLimitRing R l.right))
      (CommRingCat.ofHom (algebraMap (actualStageRing R l.right) (actualLocalizedRefinedRing R i s j k l)))
      (CommRingCat.ofHom (algebraMap (originalPrescribedDrinfeldLimitRing R) (actualLocalizedFullRing R i s)))
      (CommRingCat.ofHom (actualLocalizedRefinedToFull R i s j k l)) := by
  let t := algebraMap (actualStageRing R k.right) (actualStageRing R l.right)
    (actualLocalizedRefinedElement R i s j k)
  let f : actualStageRing R l.right →+* originalPrescribedDrinfeldLimitRing R :=
    algebraMap (actualStageRing R l.right) (originalPrescribedDrinfeldLimitRing R)
  letI := actualLocalizedRefinedFull_rebasedAway R i s j k l
  letI : IsLocalization ((Submonoid.powers t).map f) (actualLocalizedFullRing R i s) := by
    rw [Submonoid.map_powers]
    infer_instance
  exact CommRingCat.isPushout_of_isLocalization f (actualLocalizedRefinedToFull R i s j k l)
    (RingHom.ext (actualLocalizedRefinedToFull_numerator R i s j k l)) (Submonoid.powers t)

theorem actualLocalizedRefinedFull_isPullback :
    IsPullback
      (Spec.map (CommRingCat.ofHom (algebraMap (originalPrescribedDrinfeldLimitRing R) (actualLocalizedFullRing R i s))))
      (Spec.map (CommRingCat.ofHom (actualLocalizedRefinedToFull R i s j k l)))
      (Spec.map (CommRingCat.ofHom (originalPrescribedLevelToLimitRing R l.right)))
      (Spec.map (CommRingCat.ofHom (algebraMap (actualStageRing R l.right) (actualLocalizedRefinedRing R i s j k l)))) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (actualLocalizedRefinedFull_isPushout R i s j k l)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualLocalizedRefinedToFull_comp
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualLocalizedRefinedFull_isPullback

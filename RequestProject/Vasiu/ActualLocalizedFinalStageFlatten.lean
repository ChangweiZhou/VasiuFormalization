import RequestProject.Vasiu.ActualLocalizedRefinedFullScalars
import RequestProject.Vasiu.ActualLocalizedRefinementReadbacks

/-! Flatten the actual j/k/l index without replacing the original full ring.
The localization identification is proved by equality of the inverted element. -/
set_option autoImplicit false
noncomputable section
attribute [local instance 2000] Algebra.toSMul
open CategoryTheory CategoryTheory.Limits
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]
local instance flattenFull (a : ThreeDivisibleUnitDrinfeldLevel R) :
    Algebra (actualStageRing R a) (originalPrescribedDrinfeldLimitRing R) := actualStageFullAlgebra R a
local instance flattenTail (a : ThreeDivisibleUnitDrinfeldLevel R) (b : Under a) :
    Algebra (actualStageRing R a) (actualStageRing R b.right) := actualStageTailAlgebra R a b
variable (i : ThreeDivisibleUnitDrinfeldLevel R) (s : actualStageRing R i)
    (j : Under i) (k : Under j.right) (l : Under k.right)

abbrev actualLocalizedFinalIndex : Under i := { left := j.left, right := l.right, hom := (j.hom ≫ k.hom) ≫ l.hom }

theorem actualLocalizedFinalIndex_image :
    algebraMap (actualStageRing R k.right) (actualStageRing R l.right)
      (actualLocalizedRefinedElement R i s j k) =
    algebraMap (actualStageRing R i)
      (actualStageRing R (actualLocalizedFinalIndex R i j k l).right) s := by
  change ((originalPrescribedDrinfeldRingDiagram R).map l.hom)
      (((originalPrescribedDrinfeldRingDiagram R).map k.hom)
        (((originalPrescribedDrinfeldRingDiagram R).map j.hom) s)) =
    ((originalPrescribedDrinfeldRingDiagram R).map ((j.hom ≫ k.hom) ≫ l.hom)) s
  rw [Functor.map_comp,Functor.map_comp]
  rfl

theorem actualLocalizedRefined_flattenAway :
    IsLocalization.Away
      (algebraMap (actualStageRing R i)
        (actualStageRing R (actualLocalizedFinalIndex R i j k l).right) s)
      (actualLocalizedRefinedRing R i s j k l) := by
  rw [← actualLocalizedFinalIndex_image R i s j k l]
  infer_instance

def actualLocalizedRefinedFlatten :
    actualLocalizedRefinedRing R i s j k l ≃ₐ[actualStageRing R l.right]
      actualLocalizedStageRing R i s (actualLocalizedFinalIndex R i j k l) := by
  letI := actualLocalizedRefined_flattenAway R i s j k l
  exact IsLocalization.algEquiv
    (Submonoid.powers (algebraMap (actualStageRing R i)
      (actualStageRing R (actualLocalizedFinalIndex R i j k l).right) s)) _ _

@[simp] theorem actualLocalizedRefinedFlatten_numerator (x : actualStageRing R l.right) :
    actualLocalizedRefinedFlatten R i s j k l
      (algebraMap _ (actualLocalizedRefinedRing R i s j k l) x) =
    algebraMap _ (actualLocalizedStageRing R i s (actualLocalizedFinalIndex R i j k l)) x :=
  (actualLocalizedRefinedFlatten R i s j k l).commutes x

theorem actualLocalizedRefinedFlatten_full :
    (actualLocalizedStageToFull R i s (actualLocalizedFinalIndex R i j k l)).comp
      (actualLocalizedRefinedFlatten R i s j k l).toRingHom =
    actualLocalizedRefinedToFull R i s j k l := by
  letI := actualLocalizedRefined_flattenAway R i s j k l
  apply IsLocalization.ringHom_ext
    (Submonoid.powers (algebraMap (actualStageRing R i)
      (actualStageRing R (actualLocalizedFinalIndex R i j k l).right) s))
  apply RingHom.ext
  intro x
  change actualLocalizedStageToFull R i s (actualLocalizedFinalIndex R i j k l)
    ((actualLocalizedRefinedFlatten R i s j k l)
      (algebraMap (actualStageRing R l.right) (actualLocalizedRefinedRing R i s j k l) x)) =
    actualLocalizedRefinedToFull R i s j k l
      (algebraMap (actualStageRing R l.right) (actualLocalizedRefinedRing R i s j k l) x)
  rw [actualLocalizedRefinedFlatten_numerator, actualLocalizedStageToFull_numerator,
    actualLocalizedRefinedToFull_numerator]


/-- Genuine transition from the original nested model to any common later
original stage. It is not an arbitrary lift of the full map. -/
def actualLocalizedRefinedToOriginalStage {m : Under i}
    (h : actualLocalizedFinalIndex R i j k l ⟶ m) :
    actualLocalizedRefinedRing R i s j k l →+* actualLocalizedStageRing R i s m :=
  (actualLocalizedStageTransition R i s h).comp
    (actualLocalizedRefinedFlatten R i s j k l).toRingHom

@[simp] theorem actualLocalizedRefinedToOriginalStage_numerator {m : Under i}
    (h : actualLocalizedFinalIndex R i j k l ⟶ m) (x : actualStageRing R l.right) :
    actualLocalizedRefinedToOriginalStage R i s j k l h
      (algebraMap _ (actualLocalizedRefinedRing R i s j k l) x) =
    algebraMap _ (actualLocalizedStageRing R i s m)
      (((originalPrescribedDrinfeldRingDiagram R).map h.right) x) := by
  change actualLocalizedStageTransition R i s h
    ((actualLocalizedRefinedFlatten R i s j k l)
      (algebraMap (actualStageRing R l.right) (actualLocalizedRefinedRing R i s j k l) x)) = _
  rw [actualLocalizedRefinedFlatten_numerator, actualLocalizedStageTransition_numerator]

theorem actualLocalizedRefinedToOriginalStage_full {m : Under i}
    (h : actualLocalizedFinalIndex R i j k l ⟶ m) :
    (actualLocalizedStageToFull R i s m).comp
      (actualLocalizedRefinedToOriginalStage R i s j k l h) =
    actualLocalizedRefinedToFull R i s j k l := by
  rw [actualLocalizedRefinedToOriginalStage,← RingHom.comp_assoc,
    actualLocalizedStageTransition_full,actualLocalizedRefinedFlatten_full]

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualLocalizedRefinedFlatten
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualLocalizedRefinedFlatten_full
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualLocalizedRefinedToOriginalStage_full

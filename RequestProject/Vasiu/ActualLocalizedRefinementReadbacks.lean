import RequestProject.Vasiu.ActualLocalizedTailComparison

/-! Exact rebasing equations for a one-principal actual tail. No
identification of unequal localization types by definitional reduction. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R] (i : ThreeDivisibleUnitDrinfeldLevel R)

/-- A refinement of j.right gives a literal composite object of Under i. -/
def actualLocalizedCompositeIndex (j : Under i) (k : Under j.right) : Under i :=
  Under.mk (j.hom ≫ k.hom)

theorem actualLocalizedCompositeIndex_image
    (j : Under i) (k : Under j.right) (s : actualStageRing R i) :
    ((originalPrescribedDrinfeldRingDiagram R).map k.hom)
      (((originalPrescribedDrinfeldRingDiagram R).map j.hom) s) =
    ((originalPrescribedDrinfeldRingDiagram R).map
      (actualLocalizedCompositeIndex R i j k).hom) s := by
  change _ = ((originalPrescribedDrinfeldRingDiagram R).map (j.hom ≫ k.hom)) s
  rw [Functor.map_comp]
  rfl

/-- Rebase the SAME principal element at j.right before applying the full-ring
engine. This equality transports the actual full localization, rather than
postulating any map C_j → L. -/
theorem actualLocalized_rebased_full_image (j : Under i) (s : actualStageRing R i) :
    originalPrescribedLevelToLimitRing R j.right
      (((originalPrescribedDrinfeldRingDiagram R).map j.hom) s) =
    originalPrescribedLevelToLimitRing R i s := by
  exact congrArg (fun f : actualStageRing R i ⟶
    originalPrescribedDrinfeldLimitRing R => f s)
    (colimit.w (originalPrescribedDrinfeldRingDiagram R) j.hom)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualLocalizedCompositeIndex_image
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualLocalized_rebased_full_image

import RequestProject.Vasiu.OriginalControlledPatchCartesian

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The controlled scalar square for the genuinely produced finite cover.
No chosen cover, coverage proof, model or Cartesian hypothesis is supplied. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (j : Under i)

theorem chosenOriginalControlledPatch_isPullback
    (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    IsPullback
      ((chosenOriginalSaturatedPrincipalCover R i O).controlledFullPatchMap a)
      (Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i
        ((chosenOriginalSaturatedPrincipalCover R i O).element a) j)))
      (originalControlledFullStageMap R i O j)
      ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap j a) :=
  (chosenOriginalSaturatedPrincipalCover R i O).controlledPatch_isPullback j a

theorem chosenOriginalControlledPatch_square
    (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (chosenOriginalSaturatedPrincipalCover R i O).controlledFullPatchMap a ≫
      originalControlledFullStageMap R i O j =
    Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i
      ((chosenOriginalSaturatedPrincipalCover R i O).element a) j)) ≫
      (chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap j a :=
  (chosenOriginalControlledPatch_isPullback R i O j a).w

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.chosenOriginalControlledPatch_isPullback
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.chosenOriginalControlledPatch_square

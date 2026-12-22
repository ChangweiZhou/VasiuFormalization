import RequestProject.Vasiu.OriginalControlledStagePatchLifts
import RequestProject.Vasiu.OriginalControlledFullPatchLifts
import RequestProject.Vasiu.ActualLocalizedProductRestrictionSquares

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable {R : Type} [CommRing R] {i : ThreeDivisibleUnitDrinfeldLevel R}
  {O : (originalPrescribedDrinfeldLimitScheme R).Opens}
namespace OriginalSaturatedPrincipalCover
variable (C : OriginalSaturatedPrincipalCover R i O) (j : Under i)

theorem controlledPatch_isPullback (a : C.Index) :
    IsPullback (C.controlledFullPatchMap a)
      (Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i (C.element a) j)))
      (originalControlledFullStageMap R i O j) (C.controlledStagePatchMap j a) :=
  restrictedScalarSquare
    (C.fullPatchMap a)
    (Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i (C.element a) j)))
    (originalPrescribedDrinfeldLimitProjection R j.right) (C.scalarPatchMap j a)
    (actualLocalizedSingleFull_isPullback R i j (C.element a))
    (C.controlledFullPatchMap a) (C.controlledStagePatchMap j a)
    (originalControlledFullOpen R i O).ι (actualControlledStageOpen R i O j).ι
    (originalControlledFullStageMap R i O j)
    (originalControlledFullStageMap_isPullback R i O j)
    (C.controlledFullPatchMap_fac a) (C.controlledStagePatchMap_fac j a)

theorem controlledPatch_full_square (a : C.Index) :
    C.controlledFullPatchMap a ≫ originalControlledFullStageMap R i O j =
      Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i (C.element a) j)) ≫
        C.controlledStagePatchMap j a :=
  (C.controlledPatch_isPullback j a).w

end OriginalSaturatedPrincipalCover
end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.OriginalSaturatedPrincipalCover.controlledPatch_isPullback
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.OriginalSaturatedPrincipalCover.controlledPatch_full_square

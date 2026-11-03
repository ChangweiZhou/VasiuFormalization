import RequestProject.Vasiu.ActualInputComparisonGroupReadbacks
import RequestProject.Vasiu.ActualInputStagePatchCartesian
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)

open TwoPatchGroupReflection
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputPatchOriginalGroup_isPullback"
theorem inputPatchOriginalGroup_isPullback (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    IsPullback (inputPatchOriginalMap R i O A I a)
      (A.baseChange ((chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap a)).hom
      (inputPatchGroup R i O A I a).hom (inputPatchFullMap R i O A I a) :=
  IsPullback.of_iso_pullback ⟨inputPatchOriginalMap_ground R i O A I a⟩
    (inputPatchFullIso R i O A I a).symm
    (inputPatchOriginalMap_eq R i O A I a).symm (inputPatchFullIso_over R i O A I a)
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputOriginalToFullGroup_isPullback"
theorem inputOriginalToFullGroup_isPullback (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    IsPullback (inputOriginalToFullGroupMap R i O A I a)
      (A.baseChange ((chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap a)).hom
      (inputFullGroup R i O A I).hom
      ((chosenOriginalSaturatedPrincipalCover R i O).controlledFullPatchMap a) :=
  Readback.targetLiftOfEq_isPullback
    ((inputPatchOriginalGroupReadback R i O A I a).comp (inputNativeInclusionGroupReadback R i O A I a))
    ((chosenOriginalSaturatedPrincipalCover R i O).controlledFullPatchMap a)
    (inputBeta R i O A I)
    ((chosenOriginalSaturatedPrincipalCover R i O).controlledPatch_full_square (inputStage R i O A I) a).symm
    ((inputPatchOriginalGroup_isPullback R i O A I a).paste_horiz (inputStagePatch_isPullback R i O A I a))
end VasiuICM.TypedActualInputGlue

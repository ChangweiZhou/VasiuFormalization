import RequestProject.Vasiu.ChosenInputLocalComparisonReadbacks
import RequestProject.Vasiu.ActualInputPatchComparisonReadbacks
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "chosenInputLocalForward_over"
theorem chosenInputLocalForward_over (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    inputLocalForward R i O A (chosenOriginalControlledInputs R i O A) a ≫ (OriginalControlledSource.originalRestriction R i O A).hom =
      pullback.fst (pullback.fst (inputStructure R i O A (chosenOriginalControlledInputs R i O A)) (inputBeta R i O A (chosenOriginalControlledInputs R i O A)))
        (inputInclusion R i O A (chosenOriginalControlledInputs R i O A) a) ≫ pullback.snd (inputStructure R i O A (chosenOriginalControlledInputs R i O A)) (inputBeta R i O A (chosenOriginalControlledInputs R i O A)) := inputLocalForward_over R i O A (chosenOriginalControlledInputs R i O A) a
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "chosenInputLocalInverse_over"
theorem chosenInputLocalInverse_over (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    inputLocalInverse R i O A (chosenOriginalControlledInputs R i O A) a ≫ pullback.snd (inputStructure R i O A (chosenOriginalControlledInputs R i O A)) (inputBeta R i O A (chosenOriginalControlledInputs R i O A)) =
      pullback.fst (OriginalControlledSource.originalRestriction R i O A).hom
        ((chosenOriginalSaturatedPrincipalCover R i O).controlledFullPatchMap a) ≫
        (OriginalControlledSource.originalRestriction R i O A).hom := inputLocalInverse_over R i O A (chosenOriginalControlledInputs R i O A) a
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "chosenInputPatchOriginalMap_original"
theorem chosenInputPatchOriginalMap_original (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    inputPatchOriginalMap R i O A (chosenOriginalControlledInputs R i O A) a ≫
      pullback.fst ((chosenOriginalControlledInputs R i O A).models a).model.hom ((chosenOriginalControlledInputs R i O A).witnesses.schemePatchBaseMap (chosenOriginalControlledInputs R i O A).commonStage a) =
      ((chosenOriginalControlledInputs R i O A).models a).originalMap := inputPatchOriginalMap_original R i O A (chosenOriginalControlledInputs R i O A) a
end VasiuICM.TypedActualInputGlue

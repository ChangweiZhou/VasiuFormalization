import RequestProject.Vasiu.ActualInputLocalMapsGround
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "chosenInputNativeComponent_eq"
theorem chosenInputNativeComponent_eq (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    inputNativeComponent R i O A (chosenOriginalControlledInputs R i O A) a =
      pullback
        (pullback.fst ((chosenOriginalControlledInputs R i O A).witnesses.schemeControlledNativeStructure (chosenOriginalSaturatedPrincipalCover R i O) (chosenOriginalControlledInputs R i O A).commonStage)
          (originalControlledFullStageMap R i O (chosenOriginalControlledInputs R i O A).commonStage.stage))
        (((chosenOriginalControlledInputs R i O A).witnesses.schemeNativeGlueData (chosenOriginalControlledInputs R i O A).commonStage).ι a) := rfl
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "chosenInputLocalComparison_eq"
theorem chosenInputLocalComparison_eq (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    inputLocalComparison R i O A (chosenOriginalControlledInputs R i O A) a =
      inputNativeComponentIso R i O A (chosenOriginalControlledInputs R i O A) a ≪≫
        (chosenOriginalControlledInputs R i O A).witnesses.schemePatchFullIso (chosenOriginalControlledInputs R i O A).commonStage a ≪≫
          (inputOriginalComponentIso R i O A a).symm := rfl
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "chosenInputLocalForward_eq"
theorem chosenInputLocalForward_eq (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    inputLocalForward R i O A (chosenOriginalControlledInputs R i O A) a =
      (inputNativeComponentIso R i O A (chosenOriginalControlledInputs R i O A) a ≪≫ (chosenOriginalControlledInputs R i O A).witnesses.schemePatchFullIso (chosenOriginalControlledInputs R i O A).commonStage a ≪≫
        (inputOriginalComponentIso R i O A a).symm).hom ≫
      pullback.fst (OriginalControlledSource.originalRestriction R i O A).hom
        ((chosenOriginalSaturatedPrincipalCover R i O).controlledFullPatchMap a) := rfl
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "chosenInputLocalInverse_eq"
theorem chosenInputLocalInverse_eq (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    inputLocalInverse R i O A (chosenOriginalControlledInputs R i O A) a =
      (inputNativeComponentIso R i O A (chosenOriginalControlledInputs R i O A) a ≪≫ (chosenOriginalControlledInputs R i O A).witnesses.schemePatchFullIso (chosenOriginalControlledInputs R i O A).commonStage a ≪≫
        (inputOriginalComponentIso R i O A a).symm).inv ≫
      pullback.fst (pullback.fst (inputStructure R i O A (chosenOriginalControlledInputs R i O A)) (inputBeta R i O A (chosenOriginalControlledInputs R i O A)))
        (inputInclusion R i O A (chosenOriginalControlledInputs R i O A) a) := rfl
end VasiuICM.TypedActualInputGlue

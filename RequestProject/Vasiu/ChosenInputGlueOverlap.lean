import RequestProject.Vasiu.ActualInputGlueOverlap
noncomputable section
namespace VasiuICM.TypedActualInputGlue
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)


/- Exact certificate excluded only from automatic premise suggestions. -/
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "chosenInputOverlap_isPullback"
theorem chosenInputOverlap_isPullback
    (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    IsPullback ((chosenOriginalControlledInputs R i O A).witnesses.schemeNativeOverlapInclusion (chosenOriginalControlledInputs R i O A).commonStage a b)
      (((chosenOriginalControlledInputs R i O A).witnesses.schemeNativePairIso (chosenOriginalControlledInputs R i O A).commonStage a b).hom ≫
        (chosenOriginalControlledInputs R i O A).witnesses.schemeNativeOverlapInclusion (chosenOriginalControlledInputs R i O A).commonStage b a)
      (inputInclusion R i O A (chosenOriginalControlledInputs R i O A) a) (inputInclusion R i O A (chosenOriginalControlledInputs R i O A) b) :=
  inputOverlap_isPullback R i O A (chosenOriginalControlledInputs R i O A) a b

run_cmd do
  let env ← Lean.getEnv
  match env.checked.get.find? `VasiuICM.TypedActualInputGlue.chosenInputOverlap_isPullback with
  | some (.thmInfo _) => pure ()
  | _ => throwError "Missing checked chosenInputOverlap_isPullback"
  Lean.Elab.Command.liftIO do
    let err ← IO.getStderr
    err.putStrLn "CHOSEN_TYPED_OVERLAP_CHECKED"
    err.flush

end VasiuICM.TypedActualInputGlue

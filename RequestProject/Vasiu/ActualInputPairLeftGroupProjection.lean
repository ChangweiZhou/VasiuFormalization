import RequestProject.Vasiu.ActualInputLocalGroupData
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)




open TwoPatchGroupReflection

run_cmd Lean.Elab.Command.liftIO do
  let err ← IO.getStderr
  err.putStrLn "BEGIN_inputPairLeftGroupProjection"
  err.flush

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputPairLeftGroupProjection"
def inputPairLeftGroupProjection (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    Readback ((inputPatchGroup R i O A I a).baseChange (I.witnesses.schemePairLeftBase I.commonStage a b))
      (inputPatchGroup R i O A I a) (I.witnesses.schemePairLeftBase I.commonStage a b)
      (inputPairLeft R i O A I a b) :=
  Readback.projection (inputPatchGroup R i O A I a) (I.witnesses.schemePairLeftBase I.commonStage a b)

run_cmd do
  let env ← Lean.getEnv
  match env.checked.get.find? `VasiuICM.TypedActualInputGlue.inputPairLeftGroupProjection with
  | some (.defnInfo _) => pure ()
  | _ => throwError "Missing checked inputPairLeftGroupProjection"
  Lean.Elab.Command.liftIO do
    let err ← IO.getStderr
    err.putStrLn "CHECKED_inputPairLeftGroupProjection"
    err.flush

end VasiuICM.TypedActualInputGlue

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
  err.putStrLn "BEGIN_inputPairRightGroupProjection"
  err.flush

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputPairRightGroupProjection"
def inputPairRightGroupProjection (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    Readback ((inputPatchGroup R i O A I a).baseChange (I.witnesses.schemePairLeftBase I.commonStage a b))
      (inputPatchGroup R i O A I b) (I.witnesses.schemePairRightBase I.commonStage a b)
      (inputPairRight R i O A I a b) := by
  have h := ((I.witnesses.schemeNativePairGroupReadback I.commonStage a b).comp
    (Readback.projection (inputPatchGroup R i O A I b)
      (I.witnesses.schemePairLeftBase I.commonStage b a))).rebase
      (I.witnesses.schemeSwapStage_left I.commonStage a b)
  try delta VasiuICM.TypedActualInputGlue.inputStage VasiuICM.TypedActualInputGlue.inputPatchGroup VasiuICM.TypedActualInputGlue.inputPairRight VasiuICM.TypedActualInputGlue.inputPairLeft VasiuICM.TypedActualInputGlue.inputPairOriginal._proof_1 VasiuICM.TypedActualInputGlue.inputPairOriginal._proof_2 VasiuICM.TypedActualInputGlue.inputPairRight._proof_1 VasiuICM.TypedActualInputGlue.inputPairRight._proof_2 VasiuICM.TypedActualInputGlue.inputPairRight._proof_3 VasiuICM.TypedActualInputGlue.inputPatchGroup._proof_1 VasiuICM.TypedActualInputGlue.inputPatchGroup._proof_2 VasiuICM.TypedActualInputGlue.inputStage._proof_1 VasiuICM.TypedActualInputGlue.inputStage._proof_2 VasiuICM.ActualStageAtlas.ActualFinitePairWitnesses.schemeNativeOverlapInclusion VasiuICM.ActualStageAtlas.ActualFinitePairWitnesses.schemeNativePatch VasiuICM.ActualStageAtlas.ActualFinitePairWitnesses.schemeNativeOverlap._proof_1 VasiuICM.ActualStageAtlas.ActualFinitePairWitnesses.schemeNativePatch._proof_1 at h
  delta VasiuICM.TypedActualInputGlue.inputStage VasiuICM.TypedActualInputGlue.inputPatchGroup VasiuICM.TypedActualInputGlue.inputPairRight VasiuICM.TypedActualInputGlue.inputPairLeft VasiuICM.TypedActualInputGlue.inputPairOriginal._proof_1 VasiuICM.TypedActualInputGlue.inputPairOriginal._proof_2 VasiuICM.TypedActualInputGlue.inputPairRight._proof_1 VasiuICM.TypedActualInputGlue.inputPairRight._proof_2 VasiuICM.TypedActualInputGlue.inputPairRight._proof_3 VasiuICM.TypedActualInputGlue.inputPatchGroup._proof_1 VasiuICM.TypedActualInputGlue.inputPatchGroup._proof_2 VasiuICM.TypedActualInputGlue.inputStage._proof_1 VasiuICM.TypedActualInputGlue.inputStage._proof_2 VasiuICM.ActualStageAtlas.ActualFinitePairWitnesses.schemeNativeOverlapInclusion VasiuICM.ActualStageAtlas.ActualFinitePairWitnesses.schemeNativePatch VasiuICM.ActualStageAtlas.ActualFinitePairWitnesses.schemeNativeOverlap._proof_1 VasiuICM.ActualStageAtlas.ActualFinitePairWitnesses.schemeNativePatch._proof_1
  simpa only [CommGroupSchemeOver.baseChange_carrier, CommGroupSchemeOver.baseChange_hom] using! h

run_cmd do
  let env ← Lean.getEnv
  match env.checked.get.find? `VasiuICM.TypedActualInputGlue.inputPairRightGroupProjection with
  | some (.defnInfo _) => pure ()
  | _ => throwError "Missing checked inputPairRightGroupProjection"
  Lean.Elab.Command.liftIO do
    let err ← IO.getStderr
    err.putStrLn "CHECKED_inputPairRightGroupProjection"
    err.flush

end VasiuICM.TypedActualInputGlue

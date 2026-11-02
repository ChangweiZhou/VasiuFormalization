import RequestProject.Vasiu.ActualInputGlueDataView
import RequestProject.Vasiu.ActualFiniteNativeOverlapCertificate

noncomputable section
namespace VasiuICM.TypedActualInputGlue
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)

/- Exact certificate excluded only from automatic premise suggestions. -/
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputOverlap_isPullback"
theorem inputOverlap_isPullback
    (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    IsPullback (I.witnesses.schemeNativeOverlapInclusion I.commonStage a b)
      ((I.witnesses.schemeNativePairIso I.commonStage a b).hom ≫
        I.witnesses.schemeNativeOverlapInclusion I.commonStage b a)
      (inputInclusion R i O A I a) (inputInclusion R i O A I b) :=
  I.witnesses.schemeNativeOverlap_isPullback I.commonStage a b

run_cmd do
  let env ← Lean.getEnv
  match env.checked.get.find? `VasiuICM.TypedActualInputGlue.inputOverlap_isPullback with
  | some (.thmInfo _) => pure ()
  | _ => throwError "Missing checked inputOverlap_isPullback"
  Lean.Elab.Command.liftIO do
    let err ← IO.getStderr
    err.putStrLn "ARBITRARY_INPUT_OVERLAP_CHECKED"
    err.flush

end VasiuICM.TypedActualInputGlue

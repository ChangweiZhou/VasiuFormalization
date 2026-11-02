import RequestProject.Reuse.GenericTypedGlueInterface
import RequestProject.Vasiu.ActualFiniteNativeGlueData
import RequestProject.Vasiu.OriginalChosenControlledInputs

noncomputable section

namespace VasiuICM.TypedActualInputGlue
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)

def inputGlue : Scheme.GlueData :=
  I.witnesses.schemeNativeGlueData I.commonStage

def inputCarrier : Scheme := TypedNativeGlue.nativeGlued (inputGlue R i O A I)

def inputInclusion (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    I.witnesses.schemeNativePatch I.commonStage a ⟶ inputCarrier R i O A I :=
  TypedNativeGlue.nativeInclusion (inputGlue R i O A I) a

/- Exact certificate excluded only from automatic premise suggestions. -/
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputCarrier_eq"

theorem inputCarrier_eq :
    inputCarrier R i O A I = (I.witnesses.schemeNativeGlueData I.commonStage).glued := rfl

/- Exact certificate excluded only from automatic premise suggestions. -/
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputInclusion_eq"

theorem inputInclusion_eq (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    inputInclusion R i O A I a = (I.witnesses.schemeNativeGlueData I.commonStage).ι a := rfl

run_cmd do
  let env ← Lean.getEnv
  match env.checked.get.find? `VasiuICM.TypedActualInputGlue.inputInclusion_eq with
  | some (.thmInfo _) => pure ()
  | _ => throwError "Missing checked inputInclusion_eq"
  Lean.Elab.Command.liftIO do
    let err ← IO.getStderr
    err.putStrLn "ARBITRARY_INPUT_DATA_CHECKED"
    err.flush

end VasiuICM.TypedActualInputGlue

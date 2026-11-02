import RequestProject.Vasiu.ActualInputStagePatchCartesian
import RequestProject.Vasiu.ActualFiniteSchemeNativePairGroupReadback
import RequestProject.Reuse.GroupReadbackBaseEquality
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
  err.putStrLn "LOCAL_GROUP_DATA_START"
  err.flush

def inputPatchGroup (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    CommGroupSchemeOver (Spec (.of (actualLocalizedStageRing R i
      ((chosenOriginalSaturatedPrincipalCover R i O).element a) (inputStage R i O A I)))) :=
  (I.models a).model.toCommGroupSchemeOver.baseChange (I.witnesses.schemePatchBaseMap I.commonStage a)


run_cmd do
  let env ← Lean.getEnv
  match env.checked.get.find? `VasiuICM.TypedActualInputGlue.inputPatchGroup with
  | some (.defnInfo _) => pure ()
  | _ => throwError "Missing checked inputPatchGroup"
  Lean.Elab.Command.liftIO do
    let err ← IO.getStderr
    err.putStrLn "CHECKED_inputPatchGroup"
    err.flush

def inputLocalUnit (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    Spec (.of (actualLocalizedStageRing R i ((chosenOriginalSaturatedPrincipalCover R i O).element a)
      (inputStage R i O A I))) ⟶ inputCarrier R i O A I :=
  (inputPatchGroup R i O A I a).one ≫ inputInclusion R i O A I a


run_cmd do
  let env ← Lean.getEnv
  match env.checked.get.find? `VasiuICM.TypedActualInputGlue.inputLocalUnit with
  | some (.defnInfo _) => pure ()
  | _ => throwError "Missing checked inputLocalUnit"
  Lean.Elab.Command.liftIO do
    let err ← IO.getStderr
    err.putStrLn "CHECKED_inputLocalUnit"
    err.flush

def inputLocalGroupInverse (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    I.witnesses.schemeNativePatch I.commonStage a ⟶ inputCarrier R i O A I :=
  (inputPatchGroup R i O A I a).inv ≫ inputInclusion R i O A I a


run_cmd do
  let env ← Lean.getEnv
  match env.checked.get.find? `VasiuICM.TypedActualInputGlue.inputLocalGroupInverse with
  | some (.defnInfo _) => pure ()
  | _ => throwError "Missing checked inputLocalGroupInverse"
  Lean.Elab.Command.liftIO do
    let err ← IO.getStderr
    err.putStrLn "CHECKED_inputLocalGroupInverse"
    err.flush

end VasiuICM.TypedActualInputGlue

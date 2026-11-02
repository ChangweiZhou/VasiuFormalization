import RequestProject.Vasiu.ActualInputPairCartesian
import RequestProject.Vasiu.ActualInputGlueOverlap
import RequestProject.Reuse.GenericNativeIntersectionSource
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)

def inputNativeIntersection (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) : Scheme :=
  pullback
    (pullback.fst (pullback.fst (inputStructure R i O A I) (inputBeta R i O A I)) (inputInclusion R i O A I a))
    (pullback.fst (pullback.fst (inputStructure R i O A I) (inputBeta R i O A I)) (inputInclusion R i O A I b))

run_cmd do
  let env ← Lean.getEnv
  match env.checked.get.find? `VasiuICM.TypedActualInputGlue.inputNativeIntersection with
  | some (.defnInfo _) => pure ()
  | _ => throwError "Missing checked inputNativeIntersection"
  Lean.Elab.Command.liftIO do
    let err ← IO.getStderr
    err.putStrLn "NATIVE_INTERSECTION_DATA_CHECKED"
    err.flush
end VasiuICM.TypedActualInputGlue

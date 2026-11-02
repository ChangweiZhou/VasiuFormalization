import RequestProject.Vasiu.ActualInputNativeIntersectionData
import RequestProject.Vasiu.ActualInputPairOverlapCertificate
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)

def inputTheta (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    OriginalControlledSource.pairSource R i O A a b ≅ inputNativeIntersection R i O A I a b :=
  sourceNativeIntersectionIso (inputStructure R i O A I) (inputBeta R i O A I)
    (inputInclusion R i O A I a) (inputInclusion R i O A I b)
    (inputPairLeft R i O A I a b) (inputPairRight R i O A I a b)
    (inputPair_isPullback R i O A I a b)
    (inputPairOriginal R i O A I a b)
    ((A.baseChange ((chosenOriginalSaturatedPrincipalCover R i O).originalPairMap a b)).hom ≫ OriginalControlledSource.pairFullMap R i O a b)
    (inputPairOriginal_isPullback R i O A I a b)

run_cmd do
  let env ← Lean.getEnv
  match env.checked.get.find? `VasiuICM.TypedActualInputGlue.inputTheta with
  | some (.defnInfo _) => pure ()
  | _ => throwError "Missing checked inputTheta"
  Lean.Elab.Command.liftIO do
    let err ← IO.getStderr
    err.putStrLn "INPUT_THETA_ISO_CHECKED"
    err.flush
end VasiuICM.TypedActualInputGlue

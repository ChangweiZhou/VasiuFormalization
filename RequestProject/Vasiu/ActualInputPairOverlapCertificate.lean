import RequestProject.Vasiu.ActualInputPairCartesian
import RequestProject.Vasiu.ActualInputGlueOverlap
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputPair_isPullback"
theorem inputPair_isPullback (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    IsPullback (inputPairLeft R i O A I a b) (inputPairRight R i O A I a b)
      (inputInclusion R i O A I a) (inputInclusion R i O A I b) := by
  have h := inputOverlap_isPullback R i O A I a b
  try delta inputPairLeft inputPairRight inputPairOriginal._proof_1 inputPairOriginal._proof_2 inputPairRight._proof_1 inputPairRight._proof_2 inputPairRight._proof_3 ActualFinitePairWitnesses.schemeNativeOverlap ActualFinitePairWitnesses.schemeNativeOverlap._proof_1 ActualFinitePairWitnesses.schemeNativePatch._proof_1 at h
  delta inputPairLeft inputPairRight inputPairOriginal._proof_1 inputPairOriginal._proof_2 inputPairRight._proof_1 inputPairRight._proof_2 inputPairRight._proof_3 ActualFinitePairWitnesses.schemeNativeOverlap ActualFinitePairWitnesses.schemeNativeOverlap._proof_1 ActualFinitePairWitnesses.schemeNativePatch._proof_1
  exact h
end VasiuICM.TypedActualInputGlue

import RequestProject.Vasiu.ActualInputLocalGroupData
import RequestProject.Vasiu.ActualInputStagePatchReadbacks
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)

def inputRelativeSquare : Scheme := pullback (inputStructure R i O A I) (inputStructure R i O A I)
def inputRelativeSquareStructure : inputRelativeSquare R i O A I ⟶ (actualControlledStageOpen R i O (inputStage R i O A I)).toScheme :=
  pullback.fst (inputStructure R i O A I) (inputStructure R i O A I) ≫ inputStructure R i O A I
def inputProductCover : (inputRelativeSquare R i O A I).OpenCover :=
  ((chosenOriginalSaturatedPrincipalCover R i O).controlledStageOpenCover (inputStage R i O A I)).pullback₁ (inputRelativeSquareStructure R i O A I)
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputProductCover_component"
theorem inputProductCover_component (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (inputProductCover R i O A I).X a = pullback (inputRelativeSquareStructure R i O A I) ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) a) := rfl
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputProductCover_map"
theorem inputProductCover_map (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (inputProductCover R i O A I).f a = pullback.fst (inputRelativeSquareStructure R i O A I) ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) a) := rfl

end VasiuICM.TypedActualInputGlue

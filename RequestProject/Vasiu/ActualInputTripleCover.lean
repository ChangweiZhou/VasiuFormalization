import RequestProject.Vasiu.ActualInputProductCover
import RequestProject.Vasiu.OperationTripleMapNaturality
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)

def inputRelativeCube : Scheme := cubeOver (inputStructure R i O A I)
def inputRelativeCubeStructure : inputRelativeCube R i O A I ⟶ (actualControlledStageOpen R i O (inputStage R i O A I)).toScheme :=
  pullback.fst (pullback.fst (inputStructure R i O A I) (inputStructure R i O A I) ≫ inputStructure R i O A I) (inputStructure R i O A I) ≫
    (pullback.fst (inputStructure R i O A I) (inputStructure R i O A I) ≫ inputStructure R i O A I)
def inputTripleCover : (inputRelativeCube R i O A I).OpenCover :=
  ((chosenOriginalSaturatedPrincipalCover R i O).controlledStageOpenCover (inputStage R i O A I)).pullback₁ (inputRelativeCubeStructure R i O A I)
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputTripleCover_component"
theorem inputTripleCover_component (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (inputTripleCover R i O A I).X a = pullback (inputRelativeCubeStructure R i O A I) ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) a) := rfl
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputTripleCover_map"
theorem inputTripleCover_map (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (inputTripleCover R i O A I).f a = pullback.fst (inputRelativeCubeStructure R i O A I) ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) a) := rfl
end VasiuICM.TypedActualInputGlue

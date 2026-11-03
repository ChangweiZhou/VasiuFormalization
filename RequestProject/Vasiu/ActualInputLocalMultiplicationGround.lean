import RequestProject.Vasiu.ActualInputLocalMultiplication
import RequestProject.Vasiu.ActualInputProductPatchStructure
import RequestProject.Reuse.LocalProductMultiplicationGround
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)


run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputLocalMultiplication_over"
theorem inputLocalMultiplication_over (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
  inputLocalMultiplication R i O A I a ≫ (inputStructure R i O A I) =
    (inputProductCover R i O A I).f a ≫ (inputRelativeSquareStructure R i O A I) :=
  localProductMultiplicationGround (inputPatchGroup R i O A I a) (inputInclusion R i O A I a) (inputStructure R i O A I) ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) a)
    (inputStructure_patch_factor R i O A I a) (inputProductPatchIso R i O A I a).hom
    (pullback.snd (inputRelativeSquareStructure R i O A I) ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) a)) ((inputProductCover R i O A I).f a) (inputRelativeSquareStructure R i O A I)
    (inputProductPatchIso_structure R i O A I a) pullback.condition

end VasiuICM.TypedActualInputGlue

import RequestProject.Vasiu.ActualInputProductPatchIso
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputProductPatchIso_structure"
theorem inputProductPatchIso_structure (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (inputProductPatchIso R i O A I a).hom ≫ pullback.fst (inputPatchGroup R i O A I a).hom (inputPatchGroup R i O A I a).hom ≫ (inputPatchGroup R i O A I a).hom =
      pullback.snd (inputRelativeSquareStructure R i O A I) ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) a) :=
  originalProductBaseChangeComparison_hom_structure (inputStructure R i O A I) ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) a) (inputPatchGroup R i O A I a).hom (inputStagePatchIso R i O A I a).symm (inputStagePatchIso_hom_snd R i O A I a)
end VasiuICM.TypedActualInputGlue

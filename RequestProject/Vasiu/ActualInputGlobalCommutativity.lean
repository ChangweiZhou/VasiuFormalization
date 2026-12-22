import RequestProject.Vasiu.ActualInputPatchAbelian
import RequestProject.Vasiu.ActualInputCanonicalMultiplicationReadback
import RequestProject.Vasiu.OriginalOperationCommutativityWord
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputGlobalCommutativity"
theorem inputGlobalCommutativity :
    (pullbackSymmetry (inputStructure R i O A I) (inputStructure R i O A I)).hom ≫
      inputGlobalMultiplication R i O A I = inputGlobalMultiplication R i O A I := by
  apply (inputProductCover R i O A I).hom_ext
  intro a
  have h := (inputPatchAbelian R i O A I a).originalToStage_commutativity_word
    (inputStructure R i O A I)
    ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) a)
    (inputInclusion R i O A I a) (inputStructure_patch_factor R i O A I a)
    (inputGlobalMultiplication R i O A I) (inputCanonicalPairMap_mul R i O A I a)
  change inputCanonicalPairMap R i O A I a ≫ _ = inputCanonicalPairMap R i O A I a ≫ _ at h
  have h' := congrArg (fun f => (inputProductPatchIso R i O A I a).hom ≫ f) h
  simpa only [← Category.assoc, inputCanonicalPairMap_comparison] using! h'
end VasiuICM.TypedActualInputGlue

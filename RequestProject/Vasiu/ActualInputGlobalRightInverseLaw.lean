import RequestProject.Vasiu.ActualInputPatchAbelian
import RequestProject.Vasiu.ActualInputCanonicalMultiplicationReadback
import RequestProject.Vasiu.ActualInputGlobalUnitGround
import RequestProject.Vasiu.ActualInputGlobalGroupInverseGround
import RequestProject.Vasiu.OriginalOperationUnitInverseWords
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputGlobalRightInverseLaw"
theorem inputGlobalRightInverseLaw :
    invRightLift (inputStructure R i O A I) (inputGlobalGroupInverse R i O A I)
      (inputGlobalGroupInverse_over R i O A I) ≫ inputGlobalMultiplication R i O A I =
        inputStructure R i O A I ≫ inputGlobalUnit R i O A I := by
  apply (inputGlue R i O A I).openCover.hom_ext
  intro a
  simpa only [Category.assoc] using!
    (inputPatchAbelian R i O A I a).originalToStage_rightInverse_word
      (p := inputStructure R i O A I)
      (b := (chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) a)
      (q := inputInclusion R i O A I a) (hq := inputStructure_patch_factor R i O A I a)
      (oneE := inputGlobalUnit R i O A I) (invE := inputGlobalGroupInverse R i O A I)
      (mulE := inputGlobalMultiplication R i O A I) (hi := inputGlobalGroupInverse_over R i O A I)
      (hone := inputGlobalUnit_patch R i O A I a)
      (hinv := inputGlobalGroupInverse_patch R i O A I a)
      (hmul := inputCanonicalPairMap_mul R i O A I a)
end VasiuICM.TypedActualInputGlue

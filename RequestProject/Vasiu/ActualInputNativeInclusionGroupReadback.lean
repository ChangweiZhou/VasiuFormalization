import RequestProject.Vasiu.ActualInputGlobalCommGroupReadbacks
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputNativeInclusionGroupReadback"
def inputNativeInclusionGroupReadback (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    TwoPatchGroupReflection.Readback (inputPatchGroup R i O A I a)
      (inputGlobalCommGroup R i O A I)
      ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) a)
      (inputInclusion R i O A I a) :=
  ⟨inputStructure_patch_factor R i O A I a,
   inputGlobalUnit_patch R i O A I a,
   inputGlobalGroupInverse_patch R i O A I a,
   inputCanonicalPairMap_mul R i O A I a⟩
end VasiuICM.TypedActualInputGlue

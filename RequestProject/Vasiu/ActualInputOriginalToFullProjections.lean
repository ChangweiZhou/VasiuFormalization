import RequestProject.Vasiu.ActualInputComparisonGroupReadbacks
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)

open TwoPatchGroupReflection
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputOriginalToFullGroupMap_fst"
theorem inputOriginalToFullGroupMap_fst (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    inputOriginalToFullGroupMap R i O A I a ≫ pullback.fst (inputStructure R i O A I) (inputBeta R i O A I) =
      inputPatchOriginalMap R i O A I a ≫ inputInclusion R i O A I a :=
  Readback.targetLiftOfEqMap_fst _ _ _ _
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputOriginalToFullGroupMap_snd"
theorem inputOriginalToFullGroupMap_snd (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    inputOriginalToFullGroupMap R i O A I a ≫ pullback.snd (inputStructure R i O A I) (inputBeta R i O A I) =
      (A.baseChange ((chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap a)).hom ≫
        (chosenOriginalSaturatedPrincipalCover R i O).controlledFullPatchMap a :=
  Readback.targetLiftOfEqMap_snd _ _ _ _
end VasiuICM.TypedActualInputGlue

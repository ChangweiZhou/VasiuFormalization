import RequestProject.Vasiu.ActualInputProductPairSquareMaps
import RequestProject.Vasiu.ActualInputNativePairGroupInclusions
import RequestProject.Reuse.GroupReadbackMultiplicationCompatibility
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)


run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputPairMultiplication_compatibility"
theorem inputPairMultiplication_compatibility (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
  inputProductPairSquareLeft R i O A I a b ≫ (inputPatchGroup R i O A I a).mul ≫ (inputInclusion R i O A I a) =
    inputProductPairSquareRight R i O A I a b ≫ (inputPatchGroup R i O A I b).mul ≫ (inputInclusion R i O A I b) :=
  readbackMultiplicationCompatibility (TwoPatchGroupReflection.Readback.projection (inputPatchGroup R i O A I a) (I.witnesses.schemePairLeftBase I.commonStage a b))
    (inputPairRightGroupProjection R i O A I a b) (inputInclusion R i O A I a) (inputInclusion R i O A I b)
    (inputNativePairGroup_inclusions R i O A I a b)

end VasiuICM.TypedActualInputGlue

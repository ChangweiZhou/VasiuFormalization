import RequestProject.Vasiu.ActualInputLocalMultiplication
import RequestProject.Vasiu.ActualInputPairMultiplicationCompatibility
import RequestProject.Vasiu.ActualInputProductPairLeftComparison
import RequestProject.Vasiu.ActualInputProductPairRightComparison
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)


run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputLocalMultiplication_pair"
theorem inputLocalMultiplication_pair (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
  inputProductPairLeft R i O A I a b ≫ inputLocalMultiplication R i O A I a =
    inputProductPairRight R i O A I a b ≫ inputLocalMultiplication R i O A I b := by
  calc
    _ = (inputProductPairLeft R i O A I a b ≫ (inputProductPatchIso R i O A I a).hom) ≫ (inputPatchGroup R i O A I a).mul ≫ (inputInclusion R i O A I a) := (Category.assoc _ _ _).symm
    _ = ((inputProductPairIso R i O A I a b).hom ≫ inputProductPairSquareLeft R i O A I a b) ≫ (inputPatchGroup R i O A I a).mul ≫ (inputInclusion R i O A I a) :=
      congrArg (fun v => v ≫ (inputPatchGroup R i O A I a).mul ≫ (inputInclusion R i O A I a)) (inputProductPairLeft_comparison R i O A I a b)
    _ = (inputProductPairIso R i O A I a b).hom ≫ (inputProductPairSquareLeft R i O A I a b ≫ (inputPatchGroup R i O A I a).mul ≫ (inputInclusion R i O A I a)) := Category.assoc _ _ _
    _ = (inputProductPairIso R i O A I a b).hom ≫ (inputProductPairSquareRight R i O A I a b ≫ (inputPatchGroup R i O A I b).mul ≫ (inputInclusion R i O A I b)) :=
      congrArg ((inputProductPairIso R i O A I a b).hom ≫ ·) (inputPairMultiplication_compatibility R i O A I a b)
    _ = ((inputProductPairIso R i O A I a b).hom ≫ inputProductPairSquareRight R i O A I a b) ≫ (inputPatchGroup R i O A I b).mul ≫ (inputInclusion R i O A I b) := (Category.assoc _ _ _).symm
    _ = (inputProductPairRight R i O A I a b ≫ (inputProductPatchIso R i O A I b).hom) ≫ (inputPatchGroup R i O A I b).mul ≫ (inputInclusion R i O A I b) :=
      congrArg (fun v => v ≫ (inputPatchGroup R i O A I b).mul ≫ (inputInclusion R i O A I b)) (inputProductPairRight_comparison R i O A I a b).symm
    _ = _ := Category.assoc _ _ _

end VasiuICM.TypedActualInputGlue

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

theorem chosenProductOverlapReadbacks (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
  IsPullback (inputProductPairLeft R i O A (chosenOriginalControlledInputs R i O A) a b) (inputProductPairRight R i O A (chosenOriginalControlledInputs R i O A) a b)
    ((inputProductCover R i O A (chosenOriginalControlledInputs R i O A)).f a) ((inputProductCover R i O A (chosenOriginalControlledInputs R i O A)).f b) ∧
  (inputProductPairLeft R i O A (chosenOriginalControlledInputs R i O A) a b ≫ (inputProductPatchIso R i O A (chosenOriginalControlledInputs R i O A) a).hom =
    (inputProductPairIso R i O A (chosenOriginalControlledInputs R i O A) a b).hom ≫ inputProductPairSquareLeft R i O A (chosenOriginalControlledInputs R i O A) a b) ∧
  (inputProductPairRight R i O A (chosenOriginalControlledInputs R i O A) a b ≫ (inputProductPatchIso R i O A (chosenOriginalControlledInputs R i O A) b).hom =
    (inputProductPairIso R i O A (chosenOriginalControlledInputs R i O A) a b).hom ≫ inputProductPairSquareRight R i O A (chosenOriginalControlledInputs R i O A) a b) :=
  ⟨inputProductPair_isPullback R i O A (chosenOriginalControlledInputs R i O A) a b,
    inputProductPairLeft_comparison R i O A (chosenOriginalControlledInputs R i O A) a b,
    inputProductPairRight_comparison R i O A (chosenOriginalControlledInputs R i O A) a b⟩
end VasiuICM.TypedActualInputGlue
#print axioms VasiuICM.TypedActualInputGlue.chosenProductOverlapReadbacks

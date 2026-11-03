import RequestProject.Vasiu.ActualInputMultiplicationCompatibility
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)


def inputGlobalMultiplication : inputRelativeSquare R i O A I ⟶ inputCarrier R i O A I :=
  (inputProductCover R i O A I).glueMorphisms (inputLocalMultiplication R i O A I)
    (inputLocalMultiplication_overlap R i O A I)
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputGlobalMultiplication_patch"
theorem inputGlobalMultiplication_patch (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
  (inputProductCover R i O A I).f a ≫ inputGlobalMultiplication R i O A I = inputLocalMultiplication R i O A I a :=
  (inputProductCover R i O A I).ι_glueMorphisms (inputLocalMultiplication R i O A I)
    (inputLocalMultiplication_overlap R i O A I) a

end VasiuICM.TypedActualInputGlue

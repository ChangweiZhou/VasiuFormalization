import RequestProject.Vasiu.ActualInputMultiplicationPairCompatibility
import RequestProject.Reuse.GroupReadbackGluingCompatibility
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)


run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputLocalMultiplication_overlap"
theorem inputLocalMultiplication_overlap (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
  pullback.fst ((inputProductCover R i O A I).f a) ((inputProductCover R i O A I).f b) ≫ inputLocalMultiplication R i O A I a =
    pullback.snd ((inputProductCover R i O A I).f a) ((inputProductCover R i O A I).f b) ≫ inputLocalMultiplication R i O A I b :=
  pullbackCompatibility_of_isPullback (inputProductPair_isPullback R i O A I a b)
    (inputLocalMultiplication R i O A I a) (inputLocalMultiplication R i O A I b)
    (inputLocalMultiplication_pair R i O A I a b)

end VasiuICM.TypedActualInputGlue

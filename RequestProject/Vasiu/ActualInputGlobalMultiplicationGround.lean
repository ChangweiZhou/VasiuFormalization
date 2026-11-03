import RequestProject.Vasiu.ActualInputGlobalMultiplication
import RequestProject.Vasiu.ActualInputLocalMultiplicationGround
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)


run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputGlobalMultiplication_over"
theorem inputGlobalMultiplication_over :
  inputGlobalMultiplication R i O A I ≫ (inputStructure R i O A I) = (inputRelativeSquareStructure R i O A I) := by
  apply (inputProductCover R i O A I).hom_ext
  intro a
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun v => v ≫ (inputStructure R i O A I)) (inputGlobalMultiplication_patch R i O A I a)).trans
      (inputLocalMultiplication_over R i O A I a))

end VasiuICM.TypedActualInputGlue

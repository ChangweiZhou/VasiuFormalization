import RequestProject.Vasiu.ActualInputGlobalComparisonMultiplication
import RequestProject.Vasiu.ActualInputGlobalComparisonUnit
import RequestProject.Vasiu.ActualInputGlobalComparisonInverse
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputGlobalComparisonGroupReadback"
def inputGlobalComparisonGroupReadback :
    TwoPatchGroupReflection.Readback (inputFullGroup R i O A I) (inputOriginalGroup R i O A)
      (𝟙 _) (inputGlobalComparison R i O A I).hom :=
  ⟨by simpa using! inputGlobalComparison_group_over R i O A I,
   by simpa using! (inputGlobalComparison_one R i O A I).symm,
   (inputGlobalComparison_inv R i O A I).symm,
   (inputGlobalComparison_mul R i O A I).symm⟩
end VasiuICM.TypedActualInputGlue

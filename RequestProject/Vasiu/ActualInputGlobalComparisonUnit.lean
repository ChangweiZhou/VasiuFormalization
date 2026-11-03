import RequestProject.Vasiu.ActualInputGlobalComparisonOriginalTriangle
import RequestProject.Reuse.GroupReadbackComparisonWords
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputGlobalComparison_one"
theorem inputGlobalComparison_one :
    (inputFullGroup R i O A I).one ≫ (inputGlobalComparison R i O A I).hom = (inputOriginalGroup R i O A).one := by
  apply (chosenOriginalControlledFullOpenCover R i O).hom_ext
  intro a
  exact TwoPatchGroupReflection.readbackComparison_one
    (inputOriginalToFullGroupReadback R i O A I a)
    (inputOriginalRestrictionGroupReadback R i O A a)
    (inputGlobalComparison R i O A I).hom (inputGlobalComparison_original_triangle R i O A I a)
end VasiuICM.TypedActualInputGlue

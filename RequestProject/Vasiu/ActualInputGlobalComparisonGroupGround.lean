import RequestProject.Vasiu.ActualInputComparisonGroups
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputFullGroup_abelian_baseChange"
theorem inputFullGroup_abelian_baseChange : inputFullGroup R i O A I =
    ((inputGlobalAbelian R i O A I).baseChange (inputBeta R i O A I)).toCommGroupSchemeOver := rfl
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputGlobalComparison_group_over"
theorem inputGlobalComparison_group_over :
    (inputGlobalComparison R i O A I).hom ≫ (inputOriginalGroup R i O A).hom =
      (inputFullGroup R i O A I).hom := inputGlobalComparison_over R i O A I
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputGlobalComparison_group_inv_over"
theorem inputGlobalComparison_group_inv_over :
    (inputGlobalComparison R i O A I).inv ≫ (inputFullGroup R i O A I).hom =
      (inputOriginalGroup R i O A).hom := inputGlobalComparison_inv_over R i O A I
end VasiuICM.TypedActualInputGlue

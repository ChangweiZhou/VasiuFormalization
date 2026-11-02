import RequestProject.Vasiu.ChosenInputGlueOverlap
noncomputable section
namespace VasiuICM.TypedActualInputGlue
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)



/- Exact readback certificates excluded only from automatic premise suggestions. -/
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "chosenInputCarrier_eq"
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "chosenInputInclusion_eq"
theorem chosenInputCarrier_eq :
    inputCarrier R i O A (chosenOriginalControlledInputs R i O A) =
      ((chosenOriginalControlledInputs R i O A).witnesses.schemeNativeGlueData
        (chosenOriginalControlledInputs R i O A).commonStage).glued := rfl

theorem chosenInputInclusion_eq (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    inputInclusion R i O A (chosenOriginalControlledInputs R i O A) a =
      ((chosenOriginalControlledInputs R i O A).witnesses.schemeNativeGlueData
        (chosenOriginalControlledInputs R i O A).commonStage).ι a := rfl

end VasiuICM.TypedActualInputGlue

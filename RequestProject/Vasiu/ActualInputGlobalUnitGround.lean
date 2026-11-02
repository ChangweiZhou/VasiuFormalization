import RequestProject.Vasiu.ActualInputGlobalUnit
import RequestProject.Vasiu.ActualInputLocalUnitInverseGround
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputGlobalUnit_over"
theorem inputGlobalUnit_over :
    inputGlobalUnit R i O A I ≫ inputStructure R i O A I = 𝟙 _ := by
  apply ((chosenOriginalSaturatedPrincipalCover R i O).controlledStageOpenCover (inputStage R i O A I)).hom_ext
  intro a
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun f => f ≫ inputStructure R i O A I) (inputGlobalUnit_patch R i O A I a)).trans
      ((inputLocalUnit_over R i O A I a).trans (Category.comp_id _).symm))
end VasiuICM.TypedActualInputGlue

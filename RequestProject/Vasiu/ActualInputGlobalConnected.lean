import RequestProject.Vasiu.ActualInputGlobalCommGroupReadbacks
import RequestProject.Vasiu.ActualInputPatchAbelian
import RequestProject.Reuse.GeometricallyConnectedOpenCover
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputStructure_connected_fibres"
theorem inputStructure_connected_fibres : HasGeometricallyConnectedFibres (inputStructure R i O A I) := by
  apply HasGeometricallyConnectedFibres.of_actualOpenCover (inputStructure R i O A I)
    ((chosenOriginalSaturatedPrincipalCover R i O).controlledStageOpenCover (inputStage R i O A I))
  intro a
  exact (inputPatchAbelian R i O A I a).connected_fibres.of_carrier_iso
    (inputStagePatchIso R i O A I a).symm (inputStagePatchIso_hom_snd R i O A I a)
end VasiuICM.TypedActualInputGlue

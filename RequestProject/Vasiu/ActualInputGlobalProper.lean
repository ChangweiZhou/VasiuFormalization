import RequestProject.Vasiu.ActualInputGlobalCommGroupReadbacks
import RequestProject.Vasiu.ActualInputPatchAbelian
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputStructure_proper"
theorem inputStructure_proper : IsProper (inputStructure R i O A I) := by
  apply IsZariskiLocalAtTarget.of_openCover (P := @IsProper)
    ((chosenOriginalSaturatedPrincipalCover R i O).controlledStageOpenCover (inputStage R i O A I))
  intro a
  change IsProper (pullback.snd (inputStructure R i O A I)
    ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) a))
  rw [← inputStagePatchIso_inv_structure R i O A I a]
  letI : IsProper (inputPatchStructure R i O A I a) := (inputPatchAbelian R i O A I a).isProper_hom
  infer_instance
end VasiuICM.TypedActualInputGlue

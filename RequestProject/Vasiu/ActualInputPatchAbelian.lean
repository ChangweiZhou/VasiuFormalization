import RequestProject.Vasiu.ActualInputLocalGroupData
import RequestProject.Vasiu.AbelianSchemeBaseChange
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)

def inputPatchAbelian (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    AbelianSchemeCore (Spec (.of (actualLocalizedStageRing R i
      ((chosenOriginalSaturatedPrincipalCover R i O).element a) (inputStage R i O A I)))) :=
  (I.models a).model.baseChange (I.witnesses.schemePatchBaseMap I.commonStage a)
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputPatchAbelian_group"
theorem inputPatchAbelian_group (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (inputPatchAbelian R i O A I a).toCommGroupSchemeOver = inputPatchGroup R i O A I a := rfl
end VasiuICM.TypedActualInputGlue

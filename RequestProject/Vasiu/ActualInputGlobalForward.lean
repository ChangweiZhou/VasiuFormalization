import RequestProject.Vasiu.ActualInputComparisonCovers
import RequestProject.Vasiu.ActualInputForwardOverlapCompatibility
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)

/-- Descent of the actual compatible family on the genuine controlled cover. -/
def inputGlobalForward : inputFullModel R i O A I ⟶ (OriginalControlledSource.originalRestriction R i O A).carrier :=
  (inputNativeCover R i O A I).glueMorphisms
    (inputLocalForward R i O A I) (inputForward_overlap_compatibility R i O A I)

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputGlobalForward_patch"
theorem inputGlobalForward_patch (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (inputNativeCover R i O A I).f a ≫ inputGlobalForward R i O A I =
      inputLocalForward R i O A I a :=
  (inputNativeCover R i O A I).ι_glueMorphisms
    (inputLocalForward R i O A I) (inputForward_overlap_compatibility R i O A I) a
end VasiuICM.TypedActualInputGlue

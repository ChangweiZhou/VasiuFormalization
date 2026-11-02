import RequestProject.Vasiu.ActualInputComparisonCovers
import RequestProject.Vasiu.ActualInputInverseOverlapCompatibility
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
def inputGlobalInverse : (OriginalControlledSource.originalRestriction R i O A).carrier ⟶ inputFullModel R i O A I :=
  (inputOriginalCover R i O A).glueMorphisms
    (inputLocalInverse R i O A I) (inputInverse_overlap_compatibility R i O A I)

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputGlobalInverse_patch"
theorem inputGlobalInverse_patch (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (inputOriginalCover R i O A).f a ≫ inputGlobalInverse R i O A I =
      inputLocalInverse R i O A I a :=
  (inputOriginalCover R i O A).ι_glueMorphisms
    (inputLocalInverse R i O A I) (inputInverse_overlap_compatibility R i O A I) a
end VasiuICM.TypedActualInputGlue

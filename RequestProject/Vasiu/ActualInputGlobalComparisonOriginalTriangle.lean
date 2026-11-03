import RequestProject.Vasiu.ActualInputFullComponentIdentification
import RequestProject.Vasiu.ActualInputRestrictionComponentIdentification
import RequestProject.Reuse.GenericComparisonRestrictionTriangle
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputGlobalComparison_original_triangle"
theorem inputGlobalComparison_original_triangle (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    inputOriginalToFullGroupMap R i O A I a ≫ (inputGlobalComparison R i O A I).hom =
      inputOriginalRestrictionGroupMap R i O A a :=
  genericComparisonRestrictionTriangle
    (inputNativeComponentIso R i O A I a) (inputPatchFullIso R i O A I a)
    (inputOriginalComponentIso R i O A a)
    ((inputNativeCover R i O A I).f a) ((inputOriginalCover R i O A).f a)
    (inputGlobalComparison R i O A I).hom
    (inputOriginalToFullGroupMap R i O A I a) (inputOriginalRestrictionGroupMap R i O A a)
    (inputOriginalToFullGroupMap_component R i O A I a)
    (inputGlobalForward_patch R i O A I a)
    (inputOriginalRestrictionGroupMap_component R i O A a)
end VasiuICM.TypedActualInputGlue

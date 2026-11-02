import RequestProject.Vasiu.ActualInputComponentData
import RequestProject.Vasiu.OriginalControlledFullOpenCover
import Mathlib.AlgebraicGeometry.Gluing
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)

/-- Pull back the genuine native GlueData cover, without replacing its components. -/
def inputNativeCover : (inputFullModel R i O A I).OpenCover :=
  (inputGlue R i O A I).openCover.pullback₁
    (pullback.fst (inputStructure R i O A I) (inputBeta R i O A I))

/-- Pull back the proved finite principal cover of the actual controlled full open. -/
def inputOriginalCover : (OriginalControlledSource.originalRestriction R i O A).carrier.OpenCover :=
  (chosenOriginalControlledFullOpenCover R i O).pullback₁
    (OriginalControlledSource.originalRestriction R i O A).hom

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputNativeCover_component"
theorem inputNativeCover_component (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (inputNativeCover R i O A I).X a = inputNativeComponent R i O A I a := rfl
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputNativeCover_map"
theorem inputNativeCover_map (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (inputNativeCover R i O A I).f a =
      pullback.fst (pullback.fst (inputStructure R i O A I) (inputBeta R i O A I))
        (inputInclusion R i O A I a) := rfl
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputOriginalCover_component"
theorem inputOriginalCover_component (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (inputOriginalCover R i O A).X a = inputOriginalComponent R i O A a := rfl
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputOriginalCover_map"
theorem inputOriginalCover_map (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (inputOriginalCover R i O A).f a =
      pullback.fst (OriginalControlledSource.originalRestriction R i O A).hom
        ((chosenOriginalSaturatedPrincipalCover R i O).controlledFullPatchMap a) := rfl
end VasiuICM.TypedActualInputGlue

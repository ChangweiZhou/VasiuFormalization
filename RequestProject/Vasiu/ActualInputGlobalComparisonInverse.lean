import RequestProject.Vasiu.ActualInputGlobalComparisonOriginalTriangle
import RequestProject.Reuse.GroupReadbackComparisonWords
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputGlobalComparison_inv"
theorem inputGlobalComparison_inv :
    (inputFullGroup R i O A I).inv ≫ (inputGlobalComparison R i O A I).hom = (inputGlobalComparison R i O A I).hom ≫ (inputOriginalGroup R i O A).inv := by
  apply (inputNativeCover R i O A I).hom_ext
  intro a
  have h := TwoPatchGroupReflection.readbackComparison_inv
    (inputOriginalToFullGroupReadback R i O A I a)
    (inputOriginalRestrictionGroupReadback R i O A a)
    (inputGlobalComparison R i O A I).hom (inputGlobalComparison_original_triangle R i O A I a)
  rw [inputOriginalToFullGroupMap_component R i O A I a] at h
  simp only [Category.assoc] at h
  exact (cancel_epi (inputNativeComponentIso R i O A I a).inv).mp
    ((cancel_epi (inputPatchFullIso R i O A I a).inv).mp h)
end VasiuICM.TypedActualInputGlue

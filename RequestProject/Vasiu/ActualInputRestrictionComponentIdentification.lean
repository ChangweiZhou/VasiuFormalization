import RequestProject.Vasiu.ActualInputComparisonGroups
import RequestProject.Vasiu.ActualInputSourceInverseGround
import RequestProject.Reuse.LiteralSchemeOverlapReadback
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputOriginalRestrictionGroupMap_component"
theorem inputOriginalRestrictionGroupMap_component (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (inputOriginalComponentIso R i O A a).inv ≫ (inputOriginalCover R i O A).f a =
      inputOriginalRestrictionGroupMap R i O A a := by
  apply pullback.hom_ext
  · exact (Category.assoc _ _ _).trans
      ((localizedRefinedModelFullIso_inv_fst_fst A.hom (originalControlledFullInclusion R i O)
        ((chosenOriginalSaturatedPrincipalCover R i O).controlledFullPatchMap a)
        ((chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap a)
        ((chosenOriginalSaturatedPrincipalCover R i O).controlledFullPatchMap_original a)).trans
      (originalRestriction_fst A.toCommGroupSchemeOver _ _ _ _).symm)
  · exact (Category.assoc _ _ _).trans
      ((inputOriginalComponentIso_inv_base R i O A a).trans
        (originalRestriction_snd A.toCommGroupSchemeOver _ _ _ _).symm)
end VasiuICM.TypedActualInputGlue

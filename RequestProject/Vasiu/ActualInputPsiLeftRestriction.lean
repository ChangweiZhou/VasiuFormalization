import RequestProject.Vasiu.ActualInputComponentIsos
import RequestProject.Vasiu.OriginalControlledSourceIntersection
import RequestProject.Reuse.GenericSourceIntersectionReadback
import RequestProject.Reuse.OriginalRestrictionLiteral

/- Exact source-side projection normalization; automatic premise suggestion exclusion only. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas TwoPatchGroupReflection
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputPsi_left_restriction"

theorem inputPsi_left_restriction
    (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (OriginalControlledSource.psi R i O A a b).hom ≫ pullback.fst _ _ ≫
      (inputOriginalComponentIso R i O A a).hom =
    SameOriginalPatch.restrictionMap A.toCommGroupSchemeOver
      ((chosenOriginalSaturatedPrincipalCover R i O).originalPairMap a b)
      ((chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap a)
      (OriginalControlledSource.fullPairLeft R i O a b)
      ((chosenOriginalSaturatedPrincipalCover R i O).originalPair_left a b) :=
  (originalSourceIntersectionIso_first_restriction A.hom
    (originalControlledFullInclusion R i O)
    (OriginalControlledSource.fullPairLeft R i O a b)
    (OriginalControlledSource.fullPairRight R i O a b)
    ((chosenOriginalSaturatedPrincipalCover R i O).controlledFullPatchMap a)
    ((chosenOriginalSaturatedPrincipalCover R i O).controlledFullPatchMap b)
    ((chosenOriginalSaturatedPrincipalCover R i O).controlledFullPair_isPullback a b)
    ((chosenOriginalSaturatedPrincipalCover R i O).originalPairMap a b)
    (OriginalControlledSource.pairFullMap_original R i O a b)
    ((chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap a)
    ((chosenOriginalSaturatedPrincipalCover R i O).controlledFullPatchMap_original a)
    ((chosenOriginalSaturatedPrincipalCover R i O).originalPair_left a b)).trans
      (originalRestriction_eq_literal A.toCommGroupSchemeOver
        ((chosenOriginalSaturatedPrincipalCover R i O).originalPairMap a b)
        ((chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap a)
        (OriginalControlledSource.fullPairLeft R i O a b)
        ((chosenOriginalSaturatedPrincipalCover R i O).originalPair_left a b)).symm

end VasiuICM.TypedActualInputGlue
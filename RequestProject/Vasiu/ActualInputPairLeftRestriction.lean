import RequestProject.Vasiu.ActualInputPairCartesian
import RequestProject.Vasiu.ActualInputPatchComparisonReadbacks
import RequestProject.Vasiu.ActualNativePairToPatchReadback
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas TwoPatchGroupReflection
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)

abbrev inputPairRestrictionLeft (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) :=
  SameOriginalPatch.restrictionMap A.toCommGroupSchemeOver
    ((chosenOriginalSaturatedPrincipalCover R i O).originalPairMap a b)
    ((chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap a)
    (OriginalControlledSource.fullPairLeft R i O a b)
    ((chosenOriginalSaturatedPrincipalCover R i O).originalPair_left a b)

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputPairLeft_restriction"
theorem inputPairLeft_restriction (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    inputPairOriginal R i O A I a b ≫ inputPairLeft R i O A I a b =
      inputPairRestrictionLeft R i O A a b ≫ inputPatchOriginalMap R i O A I a :=
  I.witnesses.schemePatchPairLeftOriginalMap_inclusion I.commonStage a b

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputPairRestrictionLeft_over"
theorem inputPairRestrictionLeft_over (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    inputPairRestrictionLeft R i O A a b ≫
      (A.baseChange ((chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap a)).hom =
    (A.baseChange ((chosenOriginalSaturatedPrincipalCover R i O).originalPairMap a b)).hom ≫
      OriginalControlledSource.fullPairLeft R i O a b :=
  (SameOriginalPatch.restrictionReadback A.toCommGroupSchemeOver
    ((chosenOriginalSaturatedPrincipalCover R i O).originalPairMap a b)
    ((chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap a)
    (OriginalControlledSource.fullPairLeft R i O a b)
    ((chosenOriginalSaturatedPrincipalCover R i O).originalPair_left a b)).over
end VasiuICM.TypedActualInputGlue

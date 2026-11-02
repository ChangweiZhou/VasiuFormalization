import RequestProject.Vasiu.ActualInputPairRightRestriction
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas TwoPatchGroupReflection
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputPairRestrictionRight_over"
theorem inputPairRestrictionRight_over (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    inputPairRestrictionRight R i O A a b ≫
      (A.baseChange ((chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap b)).hom =
    (A.baseChange ((chosenOriginalSaturatedPrincipalCover R i O).originalPairMap a b)).hom ≫
      OriginalControlledSource.fullPairRight R i O a b :=
  (SameOriginalPatch.restrictionReadback A.toCommGroupSchemeOver
    ((chosenOriginalSaturatedPrincipalCover R i O).originalPairMap a b)
    ((chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap b)
    (OriginalControlledSource.fullPairRight R i O a b)
    ((chosenOriginalSaturatedPrincipalCover R i O).originalPair_right a b)).over
end VasiuICM.TypedActualInputGlue

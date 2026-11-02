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

abbrev inputPairRestrictionRight (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) :=
  SameOriginalPatch.restrictionMap A.toCommGroupSchemeOver
    ((chosenOriginalSaturatedPrincipalCover R i O).originalPairMap a b)
    ((chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap b)
    (OriginalControlledSource.fullPairRight R i O a b)
    ((chosenOriginalSaturatedPrincipalCover R i O).originalPair_right a b)

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputPairRight_restriction"
theorem inputPairRight_restriction (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    inputPairOriginal R i O A I a b ≫ inputPairRight R i O A I a b =
      inputPairRestrictionRight R i O A a b ≫ inputPatchOriginalMap R i O A I b := by
  have h := I.witnesses.schemeNativePairOriginalMap_inclusion I.commonStage a b
  try delta inputPairOriginal inputPairRight inputPairLeft inputPairRestrictionRight inputPatchOriginalMap OriginalControlledSource.fullPairRight OriginalControlledSource.cover inputPatchStructure._proof_1 inputPatchStructure._proof_2 inputPairRestrictionRight._proof_1 inputPairOriginal._proof_1 inputPairOriginal._proof_2 inputPairRight._proof_1 inputPairRight._proof_2 inputPairRight._proof_3 at h
  delta inputPairOriginal inputPairRight inputPairLeft inputPairRestrictionRight inputPatchOriginalMap OriginalControlledSource.fullPairRight OriginalControlledSource.cover inputPatchStructure._proof_1 inputPatchStructure._proof_2 inputPairRestrictionRight._proof_1 inputPairOriginal._proof_1 inputPairOriginal._proof_2 inputPairRight._proof_1 inputPairRight._proof_2 inputPairRight._proof_3
  exact h

end VasiuICM.TypedActualInputGlue

run_elab do
  let env ← Lean.getEnv
  match env.checked.get.find? `VasiuICM.TypedActualInputGlue.inputPairRight_restriction with
  | some (.thmInfo _) => pure ()
  | _ => throwError "Checked theorem missing"
  let out ← IO.getStdout
  out.putStrLn "RIGHT_INCLUSION_CHECKED"
  out.flush
#print axioms VasiuICM.TypedActualInputGlue.inputPairRight_restriction

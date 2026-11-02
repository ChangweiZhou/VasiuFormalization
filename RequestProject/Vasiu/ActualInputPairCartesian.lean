import RequestProject.Vasiu.ActualInputControlledStructure
import RequestProject.Vasiu.ActualControlledPairCartesian
import RequestProject.Reuse.GenericOverlapGround
import RequestProject.Vasiu.OriginalControlledSourceIntersection
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)

abbrev inputPairOriginal (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) :=
  I.witnesses.schemePatchPairLeftOriginalMap I.commonStage a b
abbrev inputPairLeft (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) :=
  I.witnesses.schemeNativeOverlapInclusion I.commonStage a b
abbrev inputPairRight (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) :=
  (I.witnesses.schemeNativePairIso I.commonStage a b).hom ≫ inputPairLeft R i O A I b a

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputPairOriginal_isPullback"
theorem inputPairOriginal_isPullback (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    IsPullback (inputPairOriginal R i O A I a b)
      ((A.baseChange ((chosenOriginalSaturatedPrincipalCover R i O).originalPairMap a b)).hom ≫
        OriginalControlledSource.pairFullMap R i O a b)
      (inputPairLeft R i O A I a b ≫ inputInclusion R i O A I a ≫ inputStructure R i O A I)
      (inputBeta R i O A I) := by
  have h := I.witnesses.schemeControlledPairOriginal_isPullback
    (chosenOriginalSaturatedPrincipalCover R i O) I.commonStage a b
  have hg := genericOverlapGround
    (pullback.snd (I.models a).model.hom (I.witnesses.schemePatchBaseMap I.commonStage a))
    (I.witnesses.schemePairLeftBase I.commonStage a b)
    (inputInclusion R i O A I a) (inputStructure R i O A I)
    ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) a)
    (inputStructure_patch_factor R i O A I a)
  exact Eq.mp (congrArg (fun z => IsPullback (inputPairOriginal R i O A I a b)
    ((A.baseChange ((chosenOriginalSaturatedPrincipalCover R i O).originalPairMap a b)).hom ≫
      OriginalControlledSource.pairFullMap R i O a b) z (inputBeta R i O A I)) hg.symm) h
end VasiuICM.TypedActualInputGlue

import RequestProject.Vasiu.ActualInputPatchComparisonData
import RequestProject.Vasiu.ActualInputPairOverlapCertificate
import RequestProject.Vasiu.ControlledStagePairIntersection
import RequestProject.Vasiu.OriginalControlledStageOpenCover
import RequestProject.Reuse.NativePatchLocalCartesian
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)


run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputStagePatch_localCartesian"
theorem inputStagePatch_localCartesian (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    IsPullback (inputPairLeft R i O A I b a)
      (inputPairRight R i O A I b a ≫ inputPatchStructure R i O A I a)
      (inputInclusion R i O A I b ≫ inputStructure R i O A I)
      ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) a) := by
  let C := chosenOriginalSaturatedPrincipalCover R i O
  letI : IsOpenImmersion (C.controlledStagePatchMap (inputStage R i O A I) a) :=
    C.controlledStagePatchMap_open (inputStage R i O A I) a
  exact nativePatchLocalCartesian
    (inputPairRight R i O A I b a) (inputPairLeft R i O A I b a)
    (pullback.snd (inputPatchStructure R i O A I b) (I.witnesses.schemePairLeftBase I.commonStage b a) ≫
      I.witnesses.schemePairRightBase I.commonStage b a)
    (inputInclusion R i O A I a) (inputInclusion R i O A I b)
    (inputStructure R i O A I) (inputPatchStructure R i O A I a)
    (inputPatchStructure R i O A I b)
    (C.controlledStagePatchMap (inputStage R i O A I) a)
    (C.controlledStagePatchMap (inputStage R i O A I) b)
    (inputPair_isPullback R i O A I b a).w.symm
    (inputStructure_patch_factor R i O A I a) (inputStructure_patch_factor R i O A I b)
    ((IsPullback.of_hasPullback (inputPatchStructure R i O A I b)
      (I.witnesses.schemePairLeftBase I.commonStage b a)).paste_vert
      (C.controlledStagePair_isPullback (inputStage R i O A I) b a))
end VasiuICM.TypedActualInputGlue

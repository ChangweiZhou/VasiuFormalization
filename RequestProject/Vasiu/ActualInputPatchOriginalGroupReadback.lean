import RequestProject.Vasiu.ActualInputPatchComparisonReadbacks
import RequestProject.Vasiu.ActualInputLocalGroupData
import RequestProject.Vasiu.ActualLocalizedModelOriginalReadback
import RequestProject.Reuse.GroupReadbackTargetLiftCartesian
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)

open TwoPatchGroupReflection
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputPatchOriginalGroupReadback"
def inputPatchOriginalGroupReadback (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    Readback (A.baseChange ((chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap a)).toCommGroupSchemeOver
      (inputPatchGroup R i O A I a) (inputPatchFullMap R i O A I a)
      (inputPatchOriginalMap R i O A I a) := by
  let r := (I.models a).originalReadback
  let h := (I.witnesses.schemePatchFullMap_square I.commonStage a).symm
  have he : Readback.targetLiftOfEqMap r (inputPatchFullMap R i O A I a)
      (I.witnesses.schemePatchBaseMap I.commonStage a) h = inputPatchOriginalMap R i O A I a := by
    apply pullback.hom_ext
    · exact (Readback.targetLiftOfEqMap_fst r _ _ h).trans
        (inputPatchOriginalMap_original R i O A I a).symm
    · exact (Readback.targetLiftOfEqMap_snd r _ _ h).trans
        (inputPatchOriginalMap_ground R i O A I a).symm
  exact he ▸ r.targetLiftOfEq (inputPatchFullMap R i O A I a)
    (I.witnesses.schemePatchBaseMap I.commonStage a) h
end VasiuICM.TypedActualInputGlue

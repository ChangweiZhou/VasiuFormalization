import RequestProject.Vasiu.ActualInputOriginalToFullProjections
import RequestProject.Vasiu.ActualInputNativeComponentReadbacks
import RequestProject.Reuse.GenericNativeRestrictionIdentification
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputOriginalToFullGroupMap_component"
theorem inputOriginalToFullGroupMap_component (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    inputOriginalToFullGroupMap R i O A I a =
      (inputPatchFullIso R i O A I a).inv ≫ (inputNativeComponentIso R i O A I a).inv ≫
        (inputNativeCover R i O A I).f a :=
  genericNativeRestrictionIdentification
    (inputStructure R i O A I) (inputBeta R i O A I) (inputInclusion R i O A I a)
    (inputNativeComponentIso R i O A I a) (inputPatchFullIso R i O A I a)
    (pullback.fst _ _) (pullback.snd _ _)
    ((chosenOriginalSaturatedPrincipalCover R i O).controlledFullPatchMap a)
    (inputPatchOriginalMap R i O A I a)
    (A.baseChange ((chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap a)).hom
    (inputOriginalToFullGroupMap R i O A I a)
    (inputNativeComponentIso_patch R i O A I a) (inputNativeComponentIso_full R i O A I a)
    (inputPatchOriginalMap_eq R i O A I a).symm (inputPatchFullIso_over R i O A I a)
    (inputOriginalToFullGroupMap_fst R i O A I a) (inputOriginalToFullGroupMap_snd R i O A I a)
end VasiuICM.TypedActualInputGlue

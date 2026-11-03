import RequestProject.Vasiu.ActualInputProductPairIso
import RequestProject.Vasiu.ActualInputNativePairGroupCartesian
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)


run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputNativePairGroup_inclusions"
theorem inputNativePairGroup_inclusions (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
  pullback.fst (inputPatchGroup R i O A I a).hom (I.witnesses.schemePairLeftBase I.commonStage a b) ≫ inputInclusion R i O A I a =
    inputPairRight R i O A I a b ≫ inputInclusion R i O A I b :=
  (inputPair_isPullback R i O A I a b).w
end VasiuICM.TypedActualInputGlue

import RequestProject.Vasiu.ActualInputPairLeftGroupProjection
import RequestProject.Vasiu.ActualInputPairRightGroupProjection
import RequestProject.Reuse.GroupReadbackGluingCompatibility
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)





run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputLocalGroupInverse_pair"
theorem inputLocalGroupInverse_pair (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    inputPairLeft R i O A I a b ≫ inputLocalGroupInverse R i O A I a =
      inputPairRight R i O A I a b ≫ inputLocalGroupInverse R i O A I b :=
  readbackInverseCompatibility (inputPairLeftGroupProjection R i O A I a b)
    (inputPairRightGroupProjection R i O A I a b) (inputInclusion R i O A I a)
    (inputInclusion R i O A I b) (inputPair_isPullback R i O A I a b).w

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputLocalGroupInverse_overlap"
theorem inputLocalGroupInverse_overlap (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    pullback.fst (inputInclusion R i O A I a) (inputInclusion R i O A I b) ≫ inputLocalGroupInverse R i O A I a =
    pullback.snd (inputInclusion R i O A I a) (inputInclusion R i O A I b) ≫ inputLocalGroupInverse R i O A I b :=
  pullbackCompatibility_of_isPullback (inputPair_isPullback R i O A I a b)
    (inputLocalGroupInverse R i O A I a) (inputLocalGroupInverse R i O A I b)
    (inputLocalGroupInverse_pair R i O A I a b)
end VasiuICM.TypedActualInputGlue

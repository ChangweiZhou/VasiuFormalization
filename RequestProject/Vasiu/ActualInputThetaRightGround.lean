import RequestProject.Vasiu.ActualInputNativeIntersectionIso
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)


run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputTheta_right_ground"
theorem inputTheta_right_ground (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (inputTheta R i O A I a b).hom ≫ pullback.snd _ _ ≫
      pullback.fst (pullback.fst (inputStructure R i O A I) (inputBeta R i O A I))
        (inputInclusion R i O A I b) ≫ pullback.snd (inputStructure R i O A I) (inputBeta R i O A I) =
      ((A.baseChange ((chosenOriginalSaturatedPrincipalCover R i O).originalPairMap a b)).hom ≫ OriginalControlledSource.pairFullMap R i O a b) :=
  sourceNativeIntersectionIso_right_ground (inputStructure R i O A I) (inputBeta R i O A I)
    (inputInclusion R i O A I a) (inputInclusion R i O A I b)
    (inputPairLeft R i O A I a b) (inputPairRight R i O A I a b)
    (inputPair_isPullback R i O A I a b)
    (inputPairOriginal R i O A I a b)
    ((A.baseChange ((chosenOriginalSaturatedPrincipalCover R i O).originalPairMap a b)).hom ≫ OriginalControlledSource.pairFullMap R i O a b)
    (inputPairOriginal_isPullback R i O A I a b)
end VasiuICM.TypedActualInputGlue

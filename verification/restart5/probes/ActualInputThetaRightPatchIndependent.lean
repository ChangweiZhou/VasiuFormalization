import RequestProject.Vasiu.ActualInputThetaRightPatch
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)


example (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (inputTheta R i O A I a b).hom ≫ pullback.snd _ _ ≫
      pullback.snd (pullback.fst (inputStructure R i O A I) (inputBeta R i O A I))
        (inputInclusion R i O A I b) =
      inputPairOriginal R i O A I a b ≫ inputPairRight R i O A I a b := inputTheta_right_patch R i O A I a b
end VasiuICM.TypedActualInputGlue
#print axioms VasiuICM.TypedActualInputGlue.inputTheta_right_patch

import RequestProject.Vasiu.ActualInputThetaLeftGround
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)


example (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (inputTheta R i O A I a b).hom ≫ pullback.fst _ _ ≫
      pullback.fst (pullback.fst (inputStructure R i O A I) (inputBeta R i O A I))
        (inputInclusion R i O A I a) ≫ pullback.snd (inputStructure R i O A I) (inputBeta R i O A I) =
      ((A.baseChange ((chosenOriginalSaturatedPrincipalCover R i O).originalPairMap a b)).hom ≫ OriginalControlledSource.pairFullMap R i O a b) := inputTheta_left_ground R i O A I a b
end VasiuICM.TypedActualInputGlue
#print axioms VasiuICM.TypedActualInputGlue.inputTheta_left_ground

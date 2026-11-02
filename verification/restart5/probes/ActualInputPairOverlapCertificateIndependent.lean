import RequestProject.Vasiu.ActualInputPairOverlapCertificate
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open VasiuICM VasiuICM.TypedActualInputGlue VasiuICM.StandardModularUniversalProjectiveCurve VasiuICM.ActualStageAtlas
example (R : Type) [CommRing R] [IsNoetherianRing R]
    (i : ThreeDivisibleUnitDrinfeldLevel R)
    (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
    (I : OriginalChosenControlledInputs R i O A)
    (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    IsPullback (inputPairLeft R i O A I a b) (inputPairRight R i O A I a b)
      (inputInclusion R i O A I a) (inputInclusion R i O A I b) :=
  inputPair_isPullback R i O A I a b
#print axioms VasiuICM.TypedActualInputGlue.inputPair_isPullback

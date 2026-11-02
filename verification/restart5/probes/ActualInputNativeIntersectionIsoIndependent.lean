import RequestProject.Vasiu.ActualInputNativeIntersectionIso
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open VasiuICM VasiuICM.TypedActualInputGlue VasiuICM.StandardModularUniversalProjectiveCurve VasiuICM.ActualStageAtlas
noncomputable example (R : Type) [CommRing R] [IsNoetherianRing R]
    (i : ThreeDivisibleUnitDrinfeldLevel R)
    (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
    (I : OriginalChosenControlledInputs R i O A)
    (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    OriginalControlledSource.pairSource R i O A a b ≅ inputNativeIntersection R i O A I a b :=
  inputTheta R i O A I a b
#print axioms VasiuICM.TypedActualInputGlue.inputTheta

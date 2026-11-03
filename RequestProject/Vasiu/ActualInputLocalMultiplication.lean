import RequestProject.Vasiu.ActualInputProductPatchIso
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)


def inputLocalMultiplication (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
  (inputProductCover R i O A I).X a ⟶ inputCarrier R i O A I :=
  (inputProductPatchIso R i O A I a).hom ≫ (inputPatchGroup R i O A I a).mul ≫ (inputInclusion R i O A I a)

end VasiuICM.TypedActualInputGlue

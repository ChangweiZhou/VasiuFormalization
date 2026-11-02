import RequestProject.Vasiu.ActualInputProductCover
import RequestProject.Vasiu.OriginalProductBaseChangeComparison
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)

def inputProductPatchIso (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (inputProductCover R i O A I).X a ≅ pullback (inputPatchGroup R i O A I a).hom (inputPatchGroup R i O A I a).hom :=
  originalProductBaseChangeComparison (inputStructure R i O A I) ((chosenOriginalSaturatedPrincipalCover R i O).controlledStagePatchMap (inputStage R i O A I) a) (inputPatchGroup R i O A I a).hom
    (inputStagePatchIso R i O A I a).symm (inputStagePatchIso_hom_snd R i O A I a)

end VasiuICM.TypedActualInputGlue

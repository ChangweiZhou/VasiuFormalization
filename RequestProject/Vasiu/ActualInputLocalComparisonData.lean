import RequestProject.Vasiu.ActualInputComponentIsos
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)

def inputLocalComparison (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    inputNativeComponent R i O A I a ≅ inputOriginalComponent R i O A a :=
  inputNativeComponentIso R i O A I a ≪≫ inputPatchFullIso R i O A I a ≪≫
    (inputOriginalComponentIso R i O A a).symm
def inputLocalForward (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    inputNativeComponent R i O A I a ⟶ (OriginalControlledSource.originalRestriction R i O A).carrier :=
  (inputLocalComparison R i O A I a).hom ≫ pullback.fst _ _
def inputLocalInverse (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    inputOriginalComponent R i O A a ⟶ inputFullModel R i O A I :=
  (inputLocalComparison R i O A I a).inv ≫ pullback.fst _ _
end VasiuICM.TypedActualInputGlue

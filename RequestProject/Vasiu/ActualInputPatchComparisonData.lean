import RequestProject.Vasiu.ActualInputControlledStructure
import RequestProject.Vasiu.ActualFiniteSinglePatchFullReadbacks
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)

def inputPatchStructure (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    I.witnesses.schemeNativePatch I.commonStage a ⟶
      Spec (.of (actualLocalizedStageRing R i ((chosenOriginalSaturatedPrincipalCover R i O).element a) (inputStage R i O A I))) :=
  pullback.snd (I.models a).model.hom (I.witnesses.schemePatchBaseMap I.commonStage a)
def inputPatchFullMap (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    Spec (.of (actualLocalizedFullRing R i ((chosenOriginalSaturatedPrincipalCover R i O).element a))) ⟶
      Spec (.of (actualLocalizedStageRing R i ((chosenOriginalSaturatedPrincipalCover R i O).element a) (inputStage R i O A I))) :=
  Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i
    ((chosenOriginalSaturatedPrincipalCover R i O).element a) (inputStage R i O A I)))
def inputPatchFullIso (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    pullback (inputPatchStructure R i O A I a) (inputPatchFullMap R i O A I a) ≅
      (A.baseChange ((chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap a)).carrier :=
  I.witnesses.schemePatchFullIso I.commonStage a
def inputPatchOriginalMap (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (A.baseChange ((chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap a)).carrier ⟶
      I.witnesses.schemeNativePatch I.commonStage a :=
  I.witnesses.schemePatchOriginalMap I.commonStage a
end VasiuICM.TypedActualInputGlue

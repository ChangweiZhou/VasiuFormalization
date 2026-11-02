import RequestProject.Vasiu.ActualInputThetaLeftPatch
import RequestProject.Vasiu.ActualInputThetaLeftGround
import RequestProject.Vasiu.ActualInputThetaRightPatch
import RequestProject.Vasiu.ActualInputThetaRightGround
import RequestProject.Vasiu.OriginalControlledSourceIntersection
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
def chosenTheta (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    OriginalControlledSource.pairSource R i O A a b ≅
      inputNativeIntersection R i O A (chosenOriginalControlledInputs R i O A) a b :=
  inputTheta R i O A (chosenOriginalControlledInputs R i O A) a b
theorem chosenTheta_left_patch (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (chosenTheta R i O A a b).hom ≫ pullback.fst _ _ ≫
      pullback.snd (pullback.fst (inputStructure R i O A (chosenOriginalControlledInputs R i O A)) (inputBeta R i O A (chosenOriginalControlledInputs R i O A)))
        (inputInclusion R i O A (chosenOriginalControlledInputs R i O A) a) =
      inputPairOriginal R i O A (chosenOriginalControlledInputs R i O A) a b ≫ inputPairLeft R i O A (chosenOriginalControlledInputs R i O A) a b := inputTheta_left_patch R i O A (chosenOriginalControlledInputs R i O A) a b
theorem chosenTheta_left_ground (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (chosenTheta R i O A a b).hom ≫ pullback.fst _ _ ≫
      pullback.fst (pullback.fst (inputStructure R i O A (chosenOriginalControlledInputs R i O A)) (inputBeta R i O A (chosenOriginalControlledInputs R i O A)))
        (inputInclusion R i O A (chosenOriginalControlledInputs R i O A) a) ≫ pullback.snd (inputStructure R i O A (chosenOriginalControlledInputs R i O A)) (inputBeta R i O A (chosenOriginalControlledInputs R i O A)) =
      ((A.baseChange ((chosenOriginalSaturatedPrincipalCover R i O).originalPairMap a b)).hom ≫ OriginalControlledSource.pairFullMap R i O a b) := inputTheta_left_ground R i O A (chosenOriginalControlledInputs R i O A) a b
theorem chosenTheta_right_patch (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (chosenTheta R i O A a b).hom ≫ pullback.snd _ _ ≫
      pullback.snd (pullback.fst (inputStructure R i O A (chosenOriginalControlledInputs R i O A)) (inputBeta R i O A (chosenOriginalControlledInputs R i O A)))
        (inputInclusion R i O A (chosenOriginalControlledInputs R i O A) b) =
      inputPairOriginal R i O A (chosenOriginalControlledInputs R i O A) a b ≫ inputPairRight R i O A (chosenOriginalControlledInputs R i O A) a b := inputTheta_right_patch R i O A (chosenOriginalControlledInputs R i O A) a b
theorem chosenTheta_right_ground (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (chosenTheta R i O A a b).hom ≫ pullback.snd _ _ ≫
      pullback.fst (pullback.fst (inputStructure R i O A (chosenOriginalControlledInputs R i O A)) (inputBeta R i O A (chosenOriginalControlledInputs R i O A)))
        (inputInclusion R i O A (chosenOriginalControlledInputs R i O A) b) ≫ pullback.snd (inputStructure R i O A (chosenOriginalControlledInputs R i O A)) (inputBeta R i O A (chosenOriginalControlledInputs R i O A)) =
      ((A.baseChange ((chosenOriginalSaturatedPrincipalCover R i O).originalPairMap a b)).hom ≫ OriginalControlledSource.pairFullMap R i O a b) := inputTheta_right_ground R i O A (chosenOriginalControlledInputs R i O A) a b
end VasiuICM.TypedActualInputGlue
#print axioms VasiuICM.TypedActualInputGlue.chosenTheta
#print axioms VasiuICM.TypedActualInputGlue.chosenTheta_left_patch
#print axioms VasiuICM.TypedActualInputGlue.chosenTheta_left_ground
#print axioms VasiuICM.TypedActualInputGlue.chosenTheta_right_patch
#print axioms VasiuICM.TypedActualInputGlue.chosenTheta_right_ground
#check VasiuICM.ActualStageAtlas.OriginalControlledSource.psi
#print axioms VasiuICM.ActualStageAtlas.OriginalControlledSource.psi
#check VasiuICM.ActualStageAtlas.OriginalControlledSource.psi_fst
#print axioms VasiuICM.ActualStageAtlas.OriginalControlledSource.psi_fst
#check VasiuICM.ActualStageAtlas.OriginalControlledSource.psi_snd
#print axioms VasiuICM.ActualStageAtlas.OriginalControlledSource.psi_snd

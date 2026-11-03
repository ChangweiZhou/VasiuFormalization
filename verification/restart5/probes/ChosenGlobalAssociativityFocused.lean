import RequestProject.Vasiu.ActualInputGlobalAssociativity
import RequestProject.Vasiu.ActualInputTriplePatchFirst
import RequestProject.Vasiu.ActualInputTriplePatchSecond
import RequestProject.Vasiu.ActualInputTriplePatchThird
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)

theorem chosenTriplePatch_first_inclusion (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (inputTriplePatchIso R i O A (chosenOriginalControlledInputs R i O A) a).hom ≫ pullback.fst (pullback.fst (inputPatchGroup R i O A (chosenOriginalControlledInputs R i O A) a).hom (inputPatchGroup R i O A (chosenOriginalControlledInputs R i O A) a).hom ≫ (inputPatchGroup R i O A (chosenOriginalControlledInputs R i O A) a).hom) (inputPatchGroup R i O A (chosenOriginalControlledInputs R i O A) a).hom ≫ pullback.fst (inputPatchGroup R i O A (chosenOriginalControlledInputs R i O A) a).hom (inputPatchGroup R i O A (chosenOriginalControlledInputs R i O A) a).hom ≫ inputInclusion R i O A (chosenOriginalControlledInputs R i O A) a =
      (inputTripleCover R i O A (chosenOriginalControlledInputs R i O A)).f a ≫ pullback.fst (pullback.fst (inputStructure R i O A (chosenOriginalControlledInputs R i O A)) (inputStructure R i O A (chosenOriginalControlledInputs R i O A)) ≫ (inputStructure R i O A (chosenOriginalControlledInputs R i O A))) (inputStructure R i O A (chosenOriginalControlledInputs R i O A)) ≫ pullback.fst (inputStructure R i O A (chosenOriginalControlledInputs R i O A)) (inputStructure R i O A (chosenOriginalControlledInputs R i O A)) := inputTriplePatchIso_first_inclusion R i O A (chosenOriginalControlledInputs R i O A) a

theorem chosenTriplePatch_second_inclusion (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (inputTriplePatchIso R i O A (chosenOriginalControlledInputs R i O A) a).hom ≫ pullback.fst (pullback.fst (inputPatchGroup R i O A (chosenOriginalControlledInputs R i O A) a).hom (inputPatchGroup R i O A (chosenOriginalControlledInputs R i O A) a).hom ≫ (inputPatchGroup R i O A (chosenOriginalControlledInputs R i O A) a).hom) (inputPatchGroup R i O A (chosenOriginalControlledInputs R i O A) a).hom ≫ pullback.snd (inputPatchGroup R i O A (chosenOriginalControlledInputs R i O A) a).hom (inputPatchGroup R i O A (chosenOriginalControlledInputs R i O A) a).hom ≫ inputInclusion R i O A (chosenOriginalControlledInputs R i O A) a =
      (inputTripleCover R i O A (chosenOriginalControlledInputs R i O A)).f a ≫ pullback.fst (pullback.fst (inputStructure R i O A (chosenOriginalControlledInputs R i O A)) (inputStructure R i O A (chosenOriginalControlledInputs R i O A)) ≫ (inputStructure R i O A (chosenOriginalControlledInputs R i O A))) (inputStructure R i O A (chosenOriginalControlledInputs R i O A)) ≫ pullback.snd (inputStructure R i O A (chosenOriginalControlledInputs R i O A)) (inputStructure R i O A (chosenOriginalControlledInputs R i O A)) := inputTriplePatchIso_second_inclusion R i O A (chosenOriginalControlledInputs R i O A) a

theorem chosenTriplePatch_third_inclusion (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (inputTriplePatchIso R i O A (chosenOriginalControlledInputs R i O A) a).hom ≫ pullback.snd (pullback.fst (inputPatchGroup R i O A (chosenOriginalControlledInputs R i O A) a).hom (inputPatchGroup R i O A (chosenOriginalControlledInputs R i O A) a).hom ≫ (inputPatchGroup R i O A (chosenOriginalControlledInputs R i O A) a).hom) (inputPatchGroup R i O A (chosenOriginalControlledInputs R i O A) a).hom ≫ inputInclusion R i O A (chosenOriginalControlledInputs R i O A) a =
      (inputTripleCover R i O A (chosenOriginalControlledInputs R i O A)).f a ≫ pullback.snd (pullback.fst (inputStructure R i O A (chosenOriginalControlledInputs R i O A)) (inputStructure R i O A (chosenOriginalControlledInputs R i O A)) ≫ (inputStructure R i O A (chosenOriginalControlledInputs R i O A))) (inputStructure R i O A (chosenOriginalControlledInputs R i O A)) := inputTriplePatchIso_third_inclusion R i O A (chosenOriginalControlledInputs R i O A) a

theorem chosenGlobalAssociativity :
    mulFirstTwo (inputStructure R i O A (chosenOriginalControlledInputs R i O A)) (inputGlobalMultiplication R i O A (chosenOriginalControlledInputs R i O A))
      (inputGlobalMultiplication_over R i O A (chosenOriginalControlledInputs R i O A)) ≫ inputGlobalMultiplication R i O A (chosenOriginalControlledInputs R i O A) =
    mulLastTwo (inputStructure R i O A (chosenOriginalControlledInputs R i O A)) (inputGlobalMultiplication R i O A (chosenOriginalControlledInputs R i O A))
      (inputGlobalMultiplication_over R i O A (chosenOriginalControlledInputs R i O A)) ≫ inputGlobalMultiplication R i O A (chosenOriginalControlledInputs R i O A) := inputGlobalAssociativity R i O A (chosenOriginalControlledInputs R i O A)
end VasiuICM.TypedActualInputGlue
#print axioms VasiuICM.TypedActualInputGlue.chosenTriplePatch_first_inclusion
#print axioms VasiuICM.TypedActualInputGlue.chosenTriplePatch_second_inclusion
#print axioms VasiuICM.TypedActualInputGlue.chosenTriplePatch_third_inclusion
#print axioms VasiuICM.TypedActualInputGlue.chosenGlobalAssociativity

import RequestProject.Vasiu.ActualInputProductPairIso
import RequestProject.Vasiu.ActualInputPairRightGroupProjection
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)


def inputProductPairSquareLeft (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) : pullback (inputNativePairGroup R i O A I a b).hom (inputNativePairGroup R i O A I a b).hom ⟶ pullback (inputPatchGroup R i O A I a).hom (inputPatchGroup R i O A I a).hom :=
  pullback.map _ _ _ _ (pullback.fst (inputPatchGroup R i O A I a).hom (I.witnesses.schemePairLeftBase I.commonStage a b)) (pullback.fst (inputPatchGroup R i O A I a).hom (I.witnesses.schemePairLeftBase I.commonStage a b)) (I.witnesses.schemePairLeftBase I.commonStage a b) (TwoPatchGroupReflection.Readback.projection (inputPatchGroup R i O A I a) (I.witnesses.schemePairLeftBase I.commonStage a b)).over.symm (TwoPatchGroupReflection.Readback.projection (inputPatchGroup R i O A I a) (I.witnesses.schemePairLeftBase I.commonStage a b)).over.symm
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputProductPairSquareLeft_fst"
theorem inputProductPairSquareLeft_fst (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
  inputProductPairSquareLeft R i O A I a b ≫ pullback.fst (inputPatchGroup R i O A I a).hom (inputPatchGroup R i O A I a).hom = pullback.fst (inputNativePairGroup R i O A I a b).hom (inputNativePairGroup R i O A I a b).hom ≫ (pullback.fst (inputPatchGroup R i O A I a).hom (I.witnesses.schemePairLeftBase I.commonStage a b)) := by
  simp only [inputProductPairSquareLeft, pullback.map, pullback.lift_fst]
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputProductPairSquareLeft_snd"
theorem inputProductPairSquareLeft_snd (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
  inputProductPairSquareLeft R i O A I a b ≫ pullback.snd (inputPatchGroup R i O A I a).hom (inputPatchGroup R i O A I a).hom = pullback.snd (inputNativePairGroup R i O A I a b).hom (inputNativePairGroup R i O A I a b).hom ≫ (pullback.fst (inputPatchGroup R i O A I a).hom (I.witnesses.schemePairLeftBase I.commonStage a b)) := by
  simp only [inputProductPairSquareLeft, pullback.map, pullback.lift_snd]

def inputProductPairSquareRight (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) : pullback (inputNativePairGroup R i O A I a b).hom (inputNativePairGroup R i O A I a b).hom ⟶ pullback (inputPatchGroup R i O A I b).hom (inputPatchGroup R i O A I b).hom :=
  pullback.map _ _ _ _ (inputPairRight R i O A I a b) (inputPairRight R i O A I a b) (I.witnesses.schemePairRightBase I.commonStage a b) (inputPairRightGroupProjection R i O A I a b).over.symm (inputPairRightGroupProjection R i O A I a b).over.symm
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputProductPairSquareRight_fst"
theorem inputProductPairSquareRight_fst (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
  inputProductPairSquareRight R i O A I a b ≫ pullback.fst (inputPatchGroup R i O A I b).hom (inputPatchGroup R i O A I b).hom = pullback.fst (inputNativePairGroup R i O A I a b).hom (inputNativePairGroup R i O A I a b).hom ≫ (inputPairRight R i O A I a b) := by
  simp only [inputProductPairSquareRight, pullback.map, pullback.lift_fst]
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputProductPairSquareRight_snd"
theorem inputProductPairSquareRight_snd (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
  inputProductPairSquareRight R i O A I a b ≫ pullback.snd (inputPatchGroup R i O A I b).hom (inputPatchGroup R i O A I b).hom = pullback.snd (inputNativePairGroup R i O A I a b).hom (inputNativePairGroup R i O A I a b).hom ≫ (inputPairRight R i O A I a b) := by
  simp only [inputProductPairSquareRight, pullback.map, pullback.lift_snd]
end VasiuICM.TypedActualInputGlue

import RequestProject.Vasiu.ActualInputPairRightRestrictionOver
import RequestProject.Vasiu.ActualInputPsiRightRestriction
import RequestProject.Vasiu.ActualInputThetaRightPatch
import RequestProject.Vasiu.ActualInputThetaRightGround
import RequestProject.Vasiu.ActualInputLocalComparisonData
import RequestProject.Vasiu.ActualInputNativeComponentReadbacks
import RequestProject.Reuse.GenericComponentTriangle
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputComponent_right_square"
theorem inputComponent_right_square (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (inputTheta R i O A I a b).hom ≫ pullback.snd _ _ ≫
      (inputLocalComparison R i O A I b).hom =
    (OriginalControlledSource.psi R i O A a b).hom ≫ pullback.snd _ _ := by
  letI : IsOpenImmersion ((chosenOriginalSaturatedPrincipalCover R i O).controlledFullPatchMap b) :=
    (chosenOriginalSaturatedPrincipalCover R i O).controlledFullPatchMap_open b
  have hp : ((inputTheta R i O A I a b).hom ≫ pullback.snd _ _) ≫
      pullback.snd (pullback.fst (inputStructure R i O A I) (inputBeta R i O A I))
        (inputInclusion R i O A I b) =
      inputPairRestrictionRight R i O A a b ≫
        (inputPatchFullIso R i O A I b).inv ≫ pullback.fst _ _ :=
    (Category.assoc _ _ _).trans ((inputTheta_right_patch R i O A I a b).trans
      ((inputPairRight_restriction R i O A I a b).trans
        (congrArg (fun f => inputPairRestrictionRight R i O A a b ≫ f)
          (inputPatchOriginalMap_eq R i O A I b))))
  have hr := congrArg (fun f => f ≫
    (chosenOriginalSaturatedPrincipalCover R i O).controlledFullPatchMap b)
    (inputPairRestrictionRight_over R i O A a b).symm
  have hg : ((inputTheta R i O A I a b).hom ≫ pullback.snd _ _) ≫
      (pullback.fst (pullback.fst (inputStructure R i O A I) (inputBeta R i O A I))
        (inputInclusion R i O A I b) ≫ pullback.snd (inputStructure R i O A I) (inputBeta R i O A I)) =
      inputPairRestrictionRight R i O A a b ≫
        (A.baseChange ((chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap b)).hom ≫
        (chosenOriginalSaturatedPrincipalCover R i O).controlledFullPatchMap b := by
    exact (Category.assoc _ _ _).trans ((inputTheta_right_ground R i O A I a b).trans
      ((congrArg (fun f => (A.baseChange ((chosenOriginalSaturatedPrincipalCover R i O).originalPairMap a b)).hom ≫ f) ((chosenOriginalSaturatedPrincipalCover R i O).controlledFullPair_isPullback a b).w).trans ((Category.assoc _ _ _).symm.trans (hr.trans (Category.assoc _ _ _)))))
  have hv := (Category.assoc _ _ _).trans (inputPsi_right_restriction R i O A a b)
  exact (Category.assoc _ _ _).symm.trans
    (component_triangle_of_projections
      (inputPatchStructure R i O A I b) (inputPatchFullMap R i O A I b)
      (inputNativeComponentIso R i O A I b) (inputPatchFullIso R i O A I b)
      (inputOriginalComponentIso R i O A b)
      _ _ (A.baseChange ((chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap b)).hom
      ((chosenOriginalSaturatedPrincipalCover R i O).controlledFullPatchMap b)
      ((inputTheta R i O A I a b).hom ≫ pullback.snd _ _)
      ((OriginalControlledSource.psi R i O A a b).hom ≫ pullback.snd _ _)
      (inputPairRestrictionRight R i O A a b)
      (inputNativeComponentIso_patch R i O A I b)
      (inputNativeComponentIso_full R i O A I b)
      (inputPatchFullIso_over R i O A I b) hp hg hv)
end VasiuICM.TypedActualInputGlue

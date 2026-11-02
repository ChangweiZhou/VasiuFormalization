import RequestProject.Vasiu.ActualInputPairLeftRestriction
import RequestProject.Vasiu.ActualInputPsiLeftRestriction
import RequestProject.Vasiu.ActualInputThetaLeftPatch
import RequestProject.Vasiu.ActualInputThetaLeftGround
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

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputComponent_left_square"
theorem inputComponent_left_square (a b : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (inputTheta R i O A I a b).hom ≫ pullback.fst _ _ ≫
      (inputLocalComparison R i O A I a).hom =
    (OriginalControlledSource.psi R i O A a b).hom ≫ pullback.fst _ _ := by
  letI : IsOpenImmersion ((chosenOriginalSaturatedPrincipalCover R i O).controlledFullPatchMap a) :=
    (chosenOriginalSaturatedPrincipalCover R i O).controlledFullPatchMap_open a
  have hp : ((inputTheta R i O A I a b).hom ≫ pullback.fst _ _) ≫
      pullback.snd (pullback.fst (inputStructure R i O A I) (inputBeta R i O A I))
        (inputInclusion R i O A I a) =
      inputPairRestrictionLeft R i O A a b ≫
        (inputPatchFullIso R i O A I a).inv ≫ pullback.fst _ _ :=
    (Category.assoc _ _ _).trans ((inputTheta_left_patch R i O A I a b).trans
      ((inputPairLeft_restriction R i O A I a b).trans
        (congrArg (fun f => inputPairRestrictionLeft R i O A a b ≫ f)
          (inputPatchOriginalMap_eq R i O A I a))))
  have hr := congrArg (fun f => f ≫
    (chosenOriginalSaturatedPrincipalCover R i O).controlledFullPatchMap a)
    (inputPairRestrictionLeft_over R i O A a b).symm
  have hg : ((inputTheta R i O A I a b).hom ≫ pullback.fst _ _) ≫
      (pullback.fst (pullback.fst (inputStructure R i O A I) (inputBeta R i O A I))
        (inputInclusion R i O A I a) ≫ pullback.snd (inputStructure R i O A I) (inputBeta R i O A I)) =
      inputPairRestrictionLeft R i O A a b ≫
        (A.baseChange ((chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap a)).hom ≫
        (chosenOriginalSaturatedPrincipalCover R i O).controlledFullPatchMap a := by
    exact (Category.assoc _ _ _).trans ((inputTheta_left_ground R i O A I a b).trans
      ((Category.assoc _ _ _).symm.trans (hr.trans (Category.assoc _ _ _))))
  have hv := (Category.assoc _ _ _).trans (inputPsi_left_restriction R i O A a b)
  exact (Category.assoc _ _ _).symm.trans
    (component_triangle_of_projections
      (inputPatchStructure R i O A I a) (inputPatchFullMap R i O A I a)
      (inputNativeComponentIso R i O A I a) (inputPatchFullIso R i O A I a)
      (inputOriginalComponentIso R i O A a)
      _ _ (A.baseChange ((chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap a)).hom
      ((chosenOriginalSaturatedPrincipalCover R i O).controlledFullPatchMap a)
      ((inputTheta R i O A I a b).hom ≫ pullback.fst _ _)
      ((OriginalControlledSource.psi R i O A a b).hom ≫ pullback.fst _ _)
      (inputPairRestrictionLeft R i O A a b)
      (inputNativeComponentIso_patch R i O A I a)
      (inputNativeComponentIso_full R i O A I a)
      (inputPatchFullIso_over R i O A I a) hp hg hv)
end VasiuICM.TypedActualInputGlue

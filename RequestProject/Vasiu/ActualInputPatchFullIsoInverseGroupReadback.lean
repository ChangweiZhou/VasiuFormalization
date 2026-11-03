import RequestProject.Vasiu.ActualInputPatchOriginalGroupReadback
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)

open TwoPatchGroupReflection
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputPatchFullIsoInverseGroupReadback"
def inputPatchFullIsoInverseGroupReadback (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    Readback (A.baseChange ((chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap a)).toCommGroupSchemeOver
      ((inputPatchGroup R i O A I a).baseChange (inputPatchFullMap R i O A I a)) (𝟙 _)
      (inputPatchFullIso R i O A I a).inv := by
  let r := inputPatchOriginalGroupReadback R i O A I a
  have h : inputPatchFullMap R i O A I a = 𝟙 _ ≫ inputPatchFullMap R i O A I a := (Category.id_comp _).symm
  have he : Readback.targetLiftOfEqMap r (𝟙 _) (inputPatchFullMap R i O A I a) h =
      (inputPatchFullIso R i O A I a).inv := by
    apply pullback.hom_ext
    · exact (Readback.targetLiftOfEqMap_fst r _ _ h).trans
        (inputPatchOriginalMap_eq R i O A I a)
    · exact (Readback.targetLiftOfEqMap_snd r _ _ h).trans
        ((Category.comp_id _).trans (inputPatchFullIso_over R i O A I a).symm)
  exact he ▸ r.targetLiftOfEq (𝟙 _) (inputPatchFullMap R i O A I a) h
end VasiuICM.TypedActualInputGlue

import RequestProject.Vasiu.ActualInputGlobalForward
import RequestProject.Vasiu.ActualInputGlobalInverse
import RequestProject.Reuse.GenericLocalRoundTrip
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputGlobalForward_inverse"
theorem inputGlobalForward_inverse :
    inputGlobalForward R i O A I ≫ inputGlobalInverse R i O A I = 𝟙 (inputFullModel R i O A I) := by
  apply (inputNativeCover R i O A I).hom_ext
  intro a
  exact (localRoundTrip_word
    ((inputNativeCover R i O A I).f a) ((inputOriginalCover R i O A).f a)
    (inputLocalComparison R i O A I a)
    (inputGlobalForward R i O A I) (inputGlobalInverse R i O A I)
    (inputGlobalForward_patch R i O A I a) (inputGlobalInverse_patch R i O A I a)).trans
    (Category.comp_id _).symm

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputGlobalInverse_forward"
theorem inputGlobalInverse_forward :
    inputGlobalInverse R i O A I ≫ inputGlobalForward R i O A I =
      𝟙 (OriginalControlledSource.originalRestriction R i O A).carrier := by
  apply (inputOriginalCover R i O A).hom_ext
  intro a
  exact (localRoundTrip_reverse_word
    ((inputNativeCover R i O A I).f a) ((inputOriginalCover R i O A).f a)
    (inputLocalComparison R i O A I a)
    (inputGlobalForward R i O A I) (inputGlobalInverse R i O A I)
    (inputGlobalForward_patch R i O A I a) (inputGlobalInverse_patch R i O A I a)).trans
    (Category.comp_id _).symm
end VasiuICM.TypedActualInputGlue

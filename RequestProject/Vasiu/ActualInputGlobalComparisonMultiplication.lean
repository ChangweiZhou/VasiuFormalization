import RequestProject.Vasiu.ActualInputFullComparisonProductMap
import RequestProject.Vasiu.ActualInputGlobalComparisonOriginalTriangle
import RequestProject.Vasiu.ActualInputGlobalComparisonGroupGround
import RequestProject.Reuse.GroupReadbackComparisonMultiplication
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TypedActualInputGlue
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (I : OriginalChosenControlledInputs R i O A)

def inputGlobalComparisonPairMap :
    pullback (inputFullGroup R i O A I).hom (inputFullGroup R i O A I).hom ⟶
      pullback (inputOriginalGroup R i O A).hom (inputOriginalGroup R i O A).hom :=
  pullback.map _ _ _ _ (inputGlobalComparison R i O A I).hom (inputGlobalComparison R i O A I).hom (𝟙 _)
    (by simpa using! (inputGlobalComparison_group_over R i O A I).symm)
    (by simpa using! (inputGlobalComparison_group_over R i O A I).symm)
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "inputGlobalComparison_mul"
theorem inputGlobalComparison_mul :
    (inputFullGroup R i O A I).mul ≫ (inputGlobalComparison R i O A I).hom =
      inputGlobalComparisonPairMap R i O A I ≫ (inputOriginalGroup R i O A).mul := by
  apply (inputFullProductCover R i O A I).hom_ext
  intro a
  rw [← inputFullOriginalProductIso_pair R i O A I a]
  have h := TwoPatchGroupReflection.readbackComparison_mul
    (inputOriginalToFullGroupReadback R i O A I a)
    (inputOriginalRestrictionGroupReadback R i O A a)
    (inputGlobalComparison R i O A I).hom
    (inputGlobalComparison_original_triangle R i O A I a)
    (inputGlobalComparison_group_over R i O A I)
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun f => (inputFullOriginalProductIso R i O A I a).hom ≫ f) h).trans
      (Category.assoc _ _ _).symm)
end VasiuICM.TypedActualInputGlue

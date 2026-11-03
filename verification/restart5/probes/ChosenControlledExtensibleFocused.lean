import RequestProject.Vasiu.ActualControlledExtensibleObligations
import RequestProject.Vasiu.OriginalChosenControlledInputs
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open ICMGeometry ActualStageAtlas
variable (R : Type) [CommRing R] [IsNoetherianRing R] (h3 : IsUnit (3 : R))
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)
  (hgen : Set.range (genericFibreProj (originalFullArithmeticMap R)).base ⊆ O)
  (hcodim : ∀ x : originalPrescribedDrinfeldLimitScheme R, x ∉ O →
    (2 : WithBot ℕ∞) ≤ ringKrullDim ((originalPrescribedDrinfeldLimitScheme R).presheaf.stalk x))
include h3 hgen hcodim in
theorem chosenControlledStage_codim_two :
    ∀ y : Spec (.of (actualStageRing R (chosenOriginalControlledInputs R i O A).commonStage.stage.right)),
      y ∉ actualControlledStageOpen R i O (chosenOriginalControlledInputs R i O A).commonStage.stage →
      (2 : WithBot ℕ∞) ≤ ringKrullDim
        ((Spec (.of (actualStageRing R (chosenOriginalControlledInputs R i O A).commonStage.stage.right))).presheaf.stalk y) :=
  (actualControlledStageOpen_extensible_obligations R h3 i O hgen hcodim
    (chosenOriginalControlledInputs R i O A).commonStage.stage).2.2
include h3 hgen hcodim in
theorem chosenControlledFull_codim_two :
    ∀ x : originalPrescribedDrinfeldLimitScheme R,
      x ∉ originalControlledFullOpen R i O →
      (2 : WithBot ℕ∞) ≤ ringKrullDim ((originalPrescribedDrinfeldLimitScheme R).presheaf.stalk x) :=
  (originalControlledFullOpen_extensible_obligations R h3 i O hgen hcodim).2.2.1
end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.chosenControlledStage_codim_two
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.chosenControlledFull_codim_two

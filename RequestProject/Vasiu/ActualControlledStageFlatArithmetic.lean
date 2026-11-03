import RequestProject.Vasiu.ActualControlledStageOpen
import RequestProject.Vasiu.OriginalPrescribedDrinfeldTransitionFiniteEtale

set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R] (i : ThreeDivisibleUnitDrinfeldLevel R) (j : Under i)

theorem actualControlledStageMap_flat : Flat (actualControlledStageMap R i j) := by
  letI : Etale (actualControlledStageMap R i j) :=
    (originalPrescribedDrinfeldTransition_spec_finiteEtale R
      (show i.val ≤ j.right.val from leOfHom j.hom) i.property _ _).2
  infer_instance

theorem actualControlledStageMap_arithmetic_over :
    actualControlledStageMap R i j ≫ originalStageArithmeticMap R i =
      originalStageArithmeticMap R j.right := by
  unfold actualControlledStageMap originalStageArithmeticMap
  change Spec.map (CommRingCat.ofHom
    (originalPrescribedDrinfeldTransition R
      (show i.val ≤ j.right.val from leOfHom j.hom) i.property _ _).toRingHom) ≫ _ = _
  rw [originalPrescribedDrinfeldTransition_spec, ← Category.assoc,
    originalPrescribedDrinfeldTransitionMap_over]
end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualControlledStageMap_flat
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualControlledStageMap_arithmetic_over

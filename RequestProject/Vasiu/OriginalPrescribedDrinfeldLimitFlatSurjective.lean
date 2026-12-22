import RequestProject.Vasiu.OriginalPrescribedDrinfeldOverLimitCone
import RequestProject.Conditional.AffineTowerLimitFaithfullyFlat

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Produced flatness and surjectivity of the literal original prescribed
inverse-limit base map, on its actual divisibility index. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]

private instance originalPrescribedTowerStageAffine
    (i : (originalPrescribedFiniteEtaleTower R).Level) :
    IsAffine ((originalPrescribedFiniteEtaleTower R).obj i) := by
  change IsAffine (Spec (CommRingCat.of
    (originalPrescribedDrinfeldAlgebra R i.val i.property).carrier))
  infer_instance

theorem originalPrescribedDrinfeldLimitBase_flat :
    Flat (originalPrescribedDrinfeldLimitBase R) :=
  (originalPrescribedFiniteEtaleTower R).limit_hom_flat
    (originalPrescribedDrinfeldOverLimitCone R) (originalPrescribedDrinfeldOverLimitCone_isLimit R)

theorem originalPrescribedDrinfeldLimitBase_surjective :
    Surjective (originalPrescribedDrinfeldLimitBase R) :=
  (originalPrescribedFiniteEtaleTower R).limit_hom_surjective
    (originalPrescribedDrinfeldOverLimitCone R) (originalPrescribedDrinfeldOverLimitCone_isLimit R)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedDrinfeldLimitBase_flat
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedDrinfeldLimitBase_surjective

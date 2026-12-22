import RequestProject.Vasiu.OriginalPrescribedDrinfeldOverLimitCone
import RequestProject.Conditional.AffineTowerLimitFaithfullyFlat

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Every literal projection of the original prescribed affine limit is flat
and surjective, by the native affine-tower theorem on the SAME checked cone. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]

private instance projectionTowerStageAffine
    (i : (originalPrescribedFiniteEtaleTower R).Level) :
    IsAffine ((originalPrescribedFiniteEtaleTower R).obj i) := by
  change IsAffine (Spec (CommRingCat.of
    (originalPrescribedDrinfeldAlgebra R i.val i.property).carrier))
  infer_instance

theorem originalPrescribedDrinfeldLimitProjection_flat_surjective
    (i : ThreeDivisibleUnitDrinfeldLevel R) :
    Flat (originalPrescribedDrinfeldLimitProjection R i) ∧
      Surjective (originalPrescribedDrinfeldLimitProjection R i) :=
  (originalPrescribedFiniteEtaleTower R).flat_and_surjective_π
    ((originalPrescribedFiniteEtaleTower R).isLimitForgetMapCone
      (originalPrescribedDrinfeldOverLimitCone_isLimit R)) i

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedDrinfeldLimitProjection_flat_surjective

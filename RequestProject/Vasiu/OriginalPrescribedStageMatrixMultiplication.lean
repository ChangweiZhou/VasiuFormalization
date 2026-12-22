import RequestProject.Vasiu.OriginalPrescribedStageMatrixCompositionReadbacks
import RequestProject.Vasiu.OriginalPrescribedPointEqualityReceiver

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Multiplication for the ACTUAL arbitrary matrix classifier maps on the
SAME original stage. The coefficient and marking equalities are produced by
actual classifier pullback and matrix-marked carrier comparisons. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open OriginalMarkedFamily
variable (R : Type) [CommRing R] {j : UnitDrinfeldLevel R}
  (D : OriginalPrescribedDrinfeldAlgebra R j) (hthree : 3 ∣ j.val)
  (A B : Matrix.GeneralLinearGroup (Fin 2) (ZMod j.val))
local instance stageMatrixMultiplicationGround : Algebra R D.carrier := outgoingSourceGroundAlgebra R D

theorem originalStageMatrixMap_mul :
    originalStageMatrixMap R D hthree A ≫ originalStageMatrixMap R D hthree B =
      originalStageMatrixMap R D hthree (A*B) :=
  D.points_ext_of_coefficientMap
    (classifierAlgHom R (originalStageMatrixMarkedFamily R D hthree (A*B))).toRingHom _ _
    (originalStageMatrixMap_composite_classifier R D hthree A B)
    (originalStageMatrixMap_spec R D hthree (A*B)).1
    ((originalStageMatrixMap_composite_first R D hthree A B).trans
      (originalStageMatrixMap_spec R D hthree (A*B)).2.1.symm)
    ((originalStageMatrixMap_composite_second R D hthree A B).trans
      (originalStageMatrixMap_spec R D hthree (A*B)).2.2.symm)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageMatrixMap_mul

import RequestProject.Vasiu.OriginalPrescribedStageMatrixPoint
import RequestProject.Vasiu.OriginalPrescribedStageMatrixHigherComparison
import RequestProject.Vasiu.OriginalCyclicOutgoingGroundTransition
import RequestProject.Vasiu.OriginalMarkedClassifierVaryingSourceSquare

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual arbitrary matrix classifier points commute with the original
finite transitions whenever their actual residue matrices are compatible.
The new classifier coefficient square is derived from the marked comparison. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree AbelianSchemeCore
variable (R : Type) [CommRing R]
  {i j : UnitDrinfeldLevel R} (hij : i ≤ j) (hthree : 3 ∣ i.val)
  (D : OriginalPrescribedDrinfeldAlgebra R i) (E : OriginalPrescribedDrinfeldAlgebra R j)
  (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod i.val))
  (B : Matrix.GeneralLinearGroup (Fin 2) (ZMod j.val))
local instance stageMatrixCompatibilityGroundD : Algebra R D.carrier := outgoingSourceGroundAlgebra R D
local instance stageMatrixCompatibilityGroundE : Algebra R E.carrier := outgoingSourceGroundAlgebra R E

theorem originalStageMatrixMap_transition
    (hAB : Matrix.GeneralLinearGroup.map (ZMod.castHom hij (ZMod i.val)) B = A) :
    originalStageMatrixMap R E (hthree.trans hij) B ≫ originalPrescribedDrinfeldTransitionMap R hij hthree D E =
      originalPrescribedDrinfeldTransitionMap R hij hthree D E ≫ originalStageMatrixMap R D hthree A := by
  have h := OriginalMarkedFamily.classifierPrescribedPoint_varyingSource_square R
    (T := D.carrier) (S := E.carrier) (i := i) (j := j)
    (originalStageMatrixMarkedFamily R D hthree A)
    (originalStageMatrixMarkedFamily R E (hthree.trans hij) B)
    (originalCyclicOutgoingGroundTransition R hij hthree D E)
    (originalStageMatrixTransitionIso R hij hthree D E A B)
    (originalStageMatrixTransitionIso_marked R hij hthree D E A B hAB)
    hij hthree D E
    (originalStageMatrixFirst R D A) (originalStageMatrixSecond R D A)
    (originalStageMatrixFirst R E B) (originalStageMatrixSecond R E B)
    (originalStageMatrixTransitionIso_higherFirst R hij hthree D E A B hAB)
    (originalStageMatrixTransitionIso_higherSecond R hij hthree D E A B hAB)
    (originalStageMatrixMap R D hthree A) (originalStageMatrixMap R E (hthree.trans hij) B)
    (originalStageMatrixMap_spec R D hthree A).1 (originalStageMatrixMap_spec R E (hthree.trans hij) B).1
    (originalStageMatrixMap_spec R D hthree A).2.1 (originalStageMatrixMap_spec R D hthree A).2.2
    (originalStageMatrixMap_spec R E (hthree.trans hij) B).2.1
    (originalStageMatrixMap_spec R E (hthree.trans hij) B).2.2
  rw [originalCyclicOutgoingGroundTransition_spec] at h
  exact h

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageMatrixMap_transition

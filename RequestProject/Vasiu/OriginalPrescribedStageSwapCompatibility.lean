import RequestProject.Vasiu.OriginalPrescribedStageSwapPoint
import RequestProject.Vasiu.OriginalPrescribedStageSwapHigherComparison
import RequestProject.Vasiu.OriginalCyclicOutgoingGroundTransition
import RequestProject.Vasiu.OriginalMarkedClassifierVaryingSourceSquare

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The actual exchanged-marking classifier commutes with the original
finite-stage transitions. All marked comparisons come from the unchanged
universal family; no classifier compatibility is assumed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree AbelianSchemeCore
variable (R : Type) [CommRing R]
  {i j : UnitDrinfeldLevel R} (hij : i ≤ j) (hthree : 3 ∣ i.val)
  (D : OriginalPrescribedDrinfeldAlgebra R i) (E : OriginalPrescribedDrinfeldAlgebra R j)
local instance originalPrescribedStageSwapCompatibilityGroundD : Algebra R D.carrier := outgoingSourceGroundAlgebra R D
local instance originalPrescribedStageSwapCompatibilityGroundE : Algebra R E.carrier := outgoingSourceGroundAlgebra R E

theorem originalStageSwapMap_transition :
    originalStageSwapMap R E ≫ originalPrescribedDrinfeldTransitionMap R hij hthree D E =
      originalPrescribedDrinfeldTransitionMap R hij hthree D E ≫ originalStageSwapMap R D := by
  have h := OriginalMarkedFamily.classifierPrescribedPoint_varyingSource_square R
    (originalStageMarkedFamily R D).swap (originalStageMarkedFamily R E).swap
      (originalCyclicOutgoingGroundTransition R hij hthree D E)
      (originalStageSwapTransitionIso R hij hthree D E)
      (originalStageSwapTransitionIso_marked R hij hthree D E)
    hij hthree D E
    (originalStageIntrinsicSecond R D) (originalStageIntrinsicFirst R D)
    (originalStageIntrinsicSecond R E) (originalStageIntrinsicFirst R E)
    (originalStageSwapTransitionIso_higherFirst R hij hthree D E)
    (originalStageSwapTransitionIso_higherSecond R hij hthree D E)
    (originalStageSwapMap R D) (originalStageSwapMap R E)
    (originalStageSwapMap_spec R D).1 (originalStageSwapMap_spec R E).1
    (originalStageSwapMap_spec R D).2.1 (originalStageSwapMap_spec R D).2.2
    (originalStageSwapMap_spec R E).2.1 (originalStageSwapMap_spec R E).2.2
  rw [originalCyclicOutgoingGroundTransition_spec] at h
  exact h

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageSwapMap_transition

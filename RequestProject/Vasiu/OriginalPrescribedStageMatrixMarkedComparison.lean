import RequestProject.Vasiu.OriginalPrescribedStageMatrixTransitionIso
import RequestProject.Vasiu.OriginalMarkedComparisonMatrixBaseChangeEquality

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual full-three matrix marking comparison across the original stage
transition; its matrix equality is produced by residue composition. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree AbelianSchemeCore
variable (R : Type) [CommRing R]
  {i j : UnitDrinfeldLevel R} (hij : i ≤ j) (hthree : 3 ∣ i.val)
  (D : OriginalPrescribedDrinfeldAlgebra R i) (E : OriginalPrescribedDrinfeldAlgebra R j)
  (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod i.val))
  (B : Matrix.GeneralLinearGroup (Fin 2) (ZMod j.val))

theorem originalStageMatrixTransitionIso_marked
    (hAB : Matrix.GeneralLinearGroup.map (ZMod.castHom hij (ZMod i.val)) B = A) :
    OriginalMarkedCarrierComparison
      (originalStageMatrixMarkedFamily R E (hthree.trans hij) B).family
      ((originalStageMatrixMarkedFamily R D hthree A).baseChange
        (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom).family
      (originalStageMatrixMarkedFamily R E (hthree.trans hij) B).first
      (originalStageMatrixMarkedFamily R E (hthree.trans hij) B).second
      ((originalStageMatrixMarkedFamily R D hthree A).baseChange
        (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom).first
      ((originalStageMatrixMarkedFamily R D hthree A).baseChange
        (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom).second
      (originalStageMatrixTransitionIso R hij hthree D E A B) :=
  OriginalMarkedFamily.markedComparison_matrixBaseChange_of_eq
    (originalStageMarkedFamily R D) (originalStageMarkedFamily R E)
    (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom
    (originalStageFamilyBaseChangeIso R hij hthree D E)
    (originalStageFamilyBaseChangeIso_marked R hij hthree D E)
    (Matrix.GeneralLinearGroup.map (ZMod.castHom hthree (ZMod 3)) A)
    (Matrix.GeneralLinearGroup.map (ZMod.castHom (hthree.trans hij) (ZMod 3)) B)
    (originalStageMatrixTransition_modThree R hij hthree A B hAB)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageMatrixTransitionIso_marked

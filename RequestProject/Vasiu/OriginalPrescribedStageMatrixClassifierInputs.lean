import RequestProject.Vasiu.OriginalPrescribedStageMatrixAlgebra

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Exact scalar and section readbacks for applying the classifier-point
composition receiver to an actual arbitrary-matrix original stage map. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree OriginalMarkedFamily
variable (R : Type) [CommRing R] {j : UnitDrinfeldLevel R}
  (D : OriginalPrescribedDrinfeldAlgebra R j) (hthree : 3 ∣ j.val)
  (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod j.val))
local instance stageMatrixClassifierGround : Algebra R D.carrier := outgoingSourceGroundAlgebra R D

theorem originalStageMatrix_classifier_input :
    Spec.map (CommRingCat.ofHom (classifierAlgHom R (originalStageMatrixMarkedFamily R D hthree A)).toRingHom) =
      Spec.map (CommRingCat.ofHom (originalStageMatrixAlgebra R D hthree A).toRingHom) ≫
        originalStageCoefficientMap R D := by
  rw [originalStageMatrixAlgebra_spec]
  have h := (originalStageMatrixMap_spec R D hthree A).1.symm
  rw [D.baseMap_eq_spec] at h
  exact h

theorem originalStageMatrix_projectedFirst_input :
    (classifierProjectedSection R (originalStageMatrixMarkedFamily R D hthree A)
      (originalStageMatrixFirst R D A)).val =
      Spec.map (CommRingCat.ofHom (originalStageMatrixAlgebra R D hthree A).toRingHom) ≫ D.first.val := by
  rw [originalStageMatrixAlgebra_spec]
  exact (originalStageMatrixMap_spec R D hthree A).2.1.symm

theorem originalStageMatrix_projectedSecond_input :
    (classifierProjectedSection R (originalStageMatrixMarkedFamily R D hthree A)
      (originalStageMatrixSecond R D A)).val =
      Spec.map (CommRingCat.ofHom (originalStageMatrixAlgebra R D hthree A).toRingHom) ≫ D.second.val := by
  rw [originalStageMatrixAlgebra_spec]
  exact (originalStageMatrixMap_spec R D hthree A).2.2.symm

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageMatrix_classifier_input
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageMatrix_projectedFirst_input
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageMatrix_projectedSecond_input

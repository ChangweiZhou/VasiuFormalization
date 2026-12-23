import RequestProject.Vasiu.OriginalPrescribedStageMatrixClassifierInputs
import RequestProject.Vasiu.OriginalClassifierPointMatrixCoefficient
import RequestProject.Vasiu.OriginalClassifierPointMatrixReadbacks
import RequestProject.Vasiu.OriginalMarkedClassifierMatrixProduct
import RequestProject.Vasiu.OriginalPrescribedStageMatrixSectionComposition

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual arbitrary-matrix composition on original classifier points, split
into exact coefficient and ordered higher-marking readbacks. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree OriginalMarkedFamily
variable (R : Type) [CommRing R] {j : UnitDrinfeldLevel R}
  (D : OriginalPrescribedDrinfeldAlgebra R j) (hthree : 3 ∣ j.val)
  (A B : Matrix.GeneralLinearGroup (Fin 2) (ZMod j.val))
local instance stageMatrixCompositionLevel : NeZero j.val :=
  ⟨Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le (by decide) j.two_le)⟩
local instance stageMatrixCompositionGround : Algebra R D.carrier := outgoingSourceGroundAlgebra R D

theorem originalStageMatrixMap_composite_classifier :
    (originalStageMatrixMap R D hthree A ≫ originalStageMatrixMap R D hthree B) ≫ D.baseMap =
      Spec.map (CommRingCat.ofHom (classifierAlgHom R
        (originalStageMatrixMarkedFamily R D hthree (A*B))).toRingHom) := by
  have h := classifierPoint_matrix_coefficient R (i := j) (T := D.carrier) D (originalStageMatrixMarkedFamily R D hthree A)
    (originalStageMatrixAlgebra R D hthree A) (originalStageMatrix_classifier_input R D hthree A)
    hthree B
  rw [originalStageMatrixAlgebra_spec] at h
  have hc := classifier_matrix_mul_eq R (originalStageMarkedFamily R D)
    (Matrix.GeneralLinearGroup.map (ZMod.castHom hthree (ZMod 3)) A)
    (Matrix.GeneralLinearGroup.map (ZMod.castHom hthree (ZMod 3)) B)
    (Matrix.GeneralLinearGroup.map (ZMod.castHom hthree (ZMod 3)) (A*B))
    (map_mul (Matrix.GeneralLinearGroup.map (ZMod.castHom hthree (ZMod 3))) A B).symm
  exact h.trans (congrArg (fun c : CoordinateRing R →ₐ[R] D.carrier =>
    Spec.map (CommRingCat.ofHom c.toRingHom)) hc)

theorem originalStageMatrixMap_composite_first :
    (originalStageMatrixMap R D hthree A ≫ originalStageMatrixMap R D hthree B) ≫ D.first.val =
      (classifierProjectedSection R (originalStageMatrixMarkedFamily R D hthree (A*B))
        (originalStageMatrixFirst R D (A*B))).val := by
  letI : NeZero j.val := ⟨by have := j.two_le; omega⟩
  have h := classifierPoint_matrix_first R (i := j) (T := D.carrier) D (originalStageMatrixMarkedFamily R D hthree A)
    (originalStageMatrixAlgebra R D hthree A) (originalStageMatrix_classifier_input R D hthree A)
    hthree B (originalStageMatrixFirst R D A) (originalStageMatrixSecond R D A)
    (originalStageMatrix_projectedFirst_input R D hthree A)
    (originalStageMatrix_projectedSecond_input R D hthree A)
  rw [originalStageMatrixAlgebra_spec] at h
  exact h.trans (classifierProjected_matrix_mul_eq R (originalStageMarkedFamily R D)
    (Matrix.GeneralLinearGroup.map (ZMod.castHom hthree (ZMod 3)) A)
    (Matrix.GeneralLinearGroup.map (ZMod.castHom hthree (ZMod 3)) B)
    (Matrix.GeneralLinearGroup.map (ZMod.castHom hthree (ZMod 3)) (A*B))
    (map_mul (Matrix.GeneralLinearGroup.map (ZMod.castHom hthree (ZMod 3))) A B).symm
    _ _ (originalStageMatrixFirst_comp R D A B))

theorem originalStageMatrixMap_composite_second :
    (originalStageMatrixMap R D hthree A ≫ originalStageMatrixMap R D hthree B) ≫ D.second.val =
      (classifierProjectedSection R (originalStageMatrixMarkedFamily R D hthree (A*B))
        (originalStageMatrixSecond R D (A*B))).val := by
  letI : NeZero j.val := ⟨by have := j.two_le; omega⟩
  have h := classifierPoint_matrix_second R (i := j) (T := D.carrier) D (originalStageMatrixMarkedFamily R D hthree A)
    (originalStageMatrixAlgebra R D hthree A) (originalStageMatrix_classifier_input R D hthree A)
    hthree B (originalStageMatrixFirst R D A) (originalStageMatrixSecond R D A)
    (originalStageMatrix_projectedFirst_input R D hthree A)
    (originalStageMatrix_projectedSecond_input R D hthree A)
  rw [originalStageMatrixAlgebra_spec] at h
  exact h.trans (classifierProjected_matrix_mul_eq R (originalStageMarkedFamily R D)
    (Matrix.GeneralLinearGroup.map (ZMod.castHom hthree (ZMod 3)) A)
    (Matrix.GeneralLinearGroup.map (ZMod.castHom hthree (ZMod 3)) B)
    (Matrix.GeneralLinearGroup.map (ZMod.castHom hthree (ZMod 3)) (A*B))
    (map_mul (Matrix.GeneralLinearGroup.map (ZMod.castHom hthree (ZMod 3))) A B).symm
    _ _ (originalStageMatrixSecond_comp R D A B))

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageMatrixMap_composite_classifier
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageMatrixMap_composite_first
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageMatrixMap_composite_second

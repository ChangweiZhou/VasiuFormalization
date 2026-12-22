import RequestProject.Vasiu.OriginalPrescribedStageMatrixBasis
import RequestProject.Vasiu.OriginalMarkedClassifierPrescribedPoint
import RequestProject.Vasiu.OriginalPrescribedDrinfeldCyclicOutgoingMap

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Arbitrary finite GL2 re-marking gives an actual point of the SAME
original stage over the NEW full-three classifier. No old-coordinate
linearity, action law, or principal-congruence hypothesis is supplied. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree OriginalMarkedFamily
variable (R : Type) [CommRing R] {j : UnitDrinfeldLevel R}
  (D : OriginalPrescribedDrinfeldAlgebra R j) (hthree : 3 ∣ j.val)
  (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod j.val))
local instance stageMatrixPointGround : Algebra R D.carrier := outgoingSourceGroundAlgebra R D

theorem originalStageMatrix_exists_point :
    ∃ f : Spec (CommRingCat.of D.carrier) ⟶ Spec (CommRingCat.of D.carrier),
      f ≫ D.baseMap = Spec.map (CommRingCat.ofHom
        (classifierAlgHom R (originalStageMatrixMarkedFamily R D hthree A)).toRingHom) ∧
      f ≫ D.first.val = (classifierProjectedSection R (originalStageMatrixMarkedFamily R D hthree A)
        (originalStageMatrixFirst R D A)).val ∧
      f ≫ D.second.val = (classifierProjectedSection R (originalStageMatrixMarkedFamily R D hthree A)
        (originalStageMatrixSecond R D A)).val := by
  exact exists_classifierPrescribedPoint R (originalStageMatrixMarkedFamily R D hthree A) D
    (originalStageMatrixFirst R D A) (originalStageMatrixSecond R D A)
    (originalStageMatrix_basis R D A)
    (originalStageMatrix_lower_first R D hthree A)
    (originalStageMatrix_lower_second R D hthree A)

def originalStageMatrixMap : Spec (CommRingCat.of D.carrier) ⟶ Spec (CommRingCat.of D.carrier) :=
  (originalStageMatrix_exists_point R D hthree A).choose

theorem originalStageMatrixMap_spec :
    originalStageMatrixMap R D hthree A ≫ D.baseMap = Spec.map (CommRingCat.ofHom
      (classifierAlgHom R (originalStageMatrixMarkedFamily R D hthree A)).toRingHom) ∧
    originalStageMatrixMap R D hthree A ≫ D.first.val =
      (classifierProjectedSection R (originalStageMatrixMarkedFamily R D hthree A)
        (originalStageMatrixFirst R D A)).val ∧
    originalStageMatrixMap R D hthree A ≫ D.second.val =
      (classifierProjectedSection R (originalStageMatrixMarkedFamily R D hthree A)
        (originalStageMatrixSecond R D A)).val :=
  (originalStageMatrix_exists_point R D hthree A).choose_spec

theorem originalStageMatrixMap_ground :
    originalStageMatrixMap R D hthree A ≫ D.baseMap ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (CoordinateRing R))) =
    D.baseMap ≫ Spec.map (CommRingCat.ofHom (algebraMap R (CoordinateRing R))) := by
  rw [← Category.assoc, (originalStageMatrixMap_spec R D hthree A).1,
    D.baseMap_eq_spec, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext r
  exact (classifierAlgHom R (originalStageMatrixMarkedFamily R D hthree A)).commutes r

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageMatrix_exists_point
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageMatrixMap_ground

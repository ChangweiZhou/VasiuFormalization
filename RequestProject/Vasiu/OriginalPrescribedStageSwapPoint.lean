import RequestProject.Vasiu.OriginalPrescribedStageMarkedFamily
import RequestProject.Vasiu.OriginalMarkedFamilySwap
import RequestProject.Vasiu.OriginalMarkedClassifierPrescribedPoint
import RequestProject.Vasiu.OriginalPrescribedDrinfeldCyclicOutgoingMap
import RequestProject.Crystalline.IntrinsicDrinfeldBasisSwap

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The actual S=P/Q exchange on one original prescribed stage. The family
is unchanged; all higher and lower-three markings are produced, and the new
coefficient point is the actual classifier of the swapped marked family. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R] {i : UnitDrinfeldLevel R}
  (D : OriginalPrescribedDrinfeldAlgebra R i)
local instance originalStageSwapGroundAlgebra : Algebra R D.carrier := outgoingSourceGroundAlgebra R D

theorem originalStageSwap_exists_point :
    ∃ l : Spec (.of D.carrier) ⟶ Spec (.of D.carrier),
      l ≫ D.baseMap = Spec.map (CommRingCat.ofHom
        (OriginalMarkedFamily.classifierAlgHom R (originalStageMarkedFamily R D).swap).toRingHom) ∧
      l ≫ D.first.val = (OriginalMarkedFamily.classifierProjectedSection R
        (originalStageMarkedFamily R D).swap (originalStageIntrinsicSecond R D)).val ∧
      l ≫ D.second.val = (OriginalMarkedFamily.classifierProjectedSection R
        (originalStageMarkedFamily R D).swap (originalStageIntrinsicFirst R D)).val := by
  apply OriginalMarkedFamily.exists_classifierPrescribedPoint
  · exact (originalStageIntrinsic_basis R D).swap
      (originalStageMarkedFamily R D).family.toCommGroupSchemeOver
  · exact originalStageIntrinsic_lower_second R D
  · exact originalStageIntrinsic_lower_first R D

def originalStageSwapMap : Spec (.of D.carrier) ⟶ Spec (.of D.carrier) :=
  (originalStageSwap_exists_point R D).choose

theorem originalStageSwapMap_spec :
    originalStageSwapMap R D ≫ D.baseMap = Spec.map (CommRingCat.ofHom
      (OriginalMarkedFamily.classifierAlgHom R (originalStageMarkedFamily R D).swap).toRingHom) ∧
    originalStageSwapMap R D ≫ D.first.val = (OriginalMarkedFamily.classifierProjectedSection R
      (originalStageMarkedFamily R D).swap (originalStageIntrinsicSecond R D)).val ∧
    originalStageSwapMap R D ≫ D.second.val = (OriginalMarkedFamily.classifierProjectedSection R
      (originalStageMarkedFamily R D).swap (originalStageIntrinsicFirst R D)).val :=
  (originalStageSwap_exists_point R D).choose_spec

theorem originalStageSwapMap_ground :
    originalStageSwapMap R D ≫ D.baseMap ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (CoordinateRing R))) =
    D.baseMap ≫ Spec.map (CommRingCat.ofHom (algebraMap R (CoordinateRing R))) := by
  rw [← Category.assoc,(originalStageSwapMap_spec R D).1,
    D.baseMap_eq_spec,← Spec.map_comp,← Spec.map_comp]
  congr 1
  ext r
  exact (OriginalMarkedFamily.classifierAlgHom R (originalStageMarkedFamily R D).swap).commutes r

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageSwap_exists_point
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageSwapMap_ground

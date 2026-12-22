import RequestProject.Vasiu.OriginalClassifierPointStagePullback
import RequestProject.Vasiu.OriginalMarkedComparisonMatrixBaseChange
import RequestProject.Vasiu.OriginalMarkedClassifierProjectionBaseChange
import RequestProject.Vasiu.OriginalPrescribedStageMatrixPoint

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree AbelianSchemeCore OriginalMarkedFamily
variable (R : Type) [CommRing R] {i : UnitDrinfeldLevel R}
  (D : OriginalPrescribedDrinfeldAlgebra R i)
local instance classifierPointMatrixCoefficientGround : Algebra R D.carrier := outgoingSourceGroundAlgebra R D
variable {T : Type} [CommRing T] [Algebra R T]
variable (M : OriginalMarkedFamily T) (φ : D.carrier →ₐ[R] T)
variable (hc : Spec.map (CommRingCat.ofHom (classifierAlgHom R M).toRingHom) =
  Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ originalStageCoefficientMap R D)
  (hthree : 3 ∣ i.val) (B : Matrix.GeneralLinearGroup (Fin 2) (ZMod i.val))
include hc in
theorem classifierPoint_matrix_coefficient :
    (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ originalStageMatrixMap R D hthree B) ≫ D.baseMap =
      Spec.map (CommRingCat.ofHom (classifierAlgHom R
        (M.matrix (Matrix.GeneralLinearGroup.map (ZMod.castHom hthree (ZMod 3)) B))).toRingHom) := by
  have he := markedComparison_matrixBaseChange (originalStageMarkedFamily R D) M φ.toRingHom
    (classifierPointStagePullbackIso R D M φ hc)
    (classifierPointStagePullbackIso_marked R D M φ hc)
    (Matrix.GeneralLinearGroup.map (ZMod.castHom hthree (ZMod 3)) B)
  have heq := (classifierAlgHom_eq_iff R
    (M.matrix (Matrix.GeneralLinearGroup.map (ZMod.castHom hthree (ZMod 3)) B))
    ((originalStageMatrixMarkedFamily R D hthree B).baseChange φ.toRingHom)).2 ⟨_,he⟩
  rw [heq,classifierAlgHom_baseChange,nativeAlgHomSpec_comp,Category.assoc,
    (originalStageMatrixMap_spec R D hthree B).1]

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.classifierPoint_matrix_coefficient

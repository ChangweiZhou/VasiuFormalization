import RequestProject.Vasiu.OriginalPrescribedStageMatrixPoint
import RequestProject.Vasiu.SpecOverNativeAlgebraMap

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The arbitrary matrix stage map preserves the original ground algebra,
not the old coefficient algebra. This is the literal scalar map used by
subsequent classifier pullback comparisons. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R] {j : UnitDrinfeldLevel R}
  (D : OriginalPrescribedDrinfeldAlgebra R j) (hthree : 3 ∣ j.val)
  (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod j.val))
local instance originalStageMatrixAlgebraGround : Algebra R D.carrier := outgoingSourceGroundAlgebra R D

theorem originalStageMatrixMap_nativeGround :
    originalStageMatrixMap R D hthree A ≫ Spec.map (CommRingCat.ofHom (algebraMap R D.carrier)) =
      Spec.map (CommRingCat.ofHom (algebraMap R D.carrier)) := by
  have h := originalStageMatrixMap_ground R D hthree A
  rw [D.baseMap_eq_spec, ← Spec.map_comp] at h
  exact h

def originalStageMatrixAlgebra : D.carrier →ₐ[R] D.carrier :=
  specOverNativeAlgHom (originalStageMatrixMap R D hthree A)
    (originalStageMatrixMap_nativeGround R D hthree A)

theorem originalStageMatrixAlgebra_spec :
    Spec.map (CommRingCat.ofHom (originalStageMatrixAlgebra R D hthree A).toRingHom) =
      originalStageMatrixMap R D hthree A :=
  specOverNativeAlgHom_spec _ _

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageMatrixAlgebra_spec

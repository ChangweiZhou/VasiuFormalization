import RequestProject.Vasiu.OriginalPrescribedStageClassifierReadbacks

/-! The actual swap map induces an algebra map for the already fixed
original ground scalars, with no replacement of the coefficient action. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R] {i : UnitDrinfeldLevel R}
  (D : OriginalPrescribedDrinfeldAlgebra R i)
local instance originalPrescribedStageSwapAlgebraGroundD : Algebra R D.carrier := outgoingSourceGroundAlgebra R D

theorem originalStageSwapMap_nativeGround :
    originalStageSwapMap R D ≫ Spec.map (CommRingCat.ofHom (algebraMap R D.carrier)) =
      Spec.map (CommRingCat.ofHom (algebraMap R D.carrier)) := by
  have h := originalStageSwapMap_ground R D
  rw [D.baseMap_eq_spec,← Spec.map_comp] at h
  exact h

def originalStageSwapAlgebra : D.carrier →ₐ[R] D.carrier :=
  specOverNativeAlgHom (originalStageSwapMap R D) (originalStageSwapMap_nativeGround R D)

theorem originalStageSwapAlgebra_spec :
    Spec.map (CommRingCat.ofHom (originalStageSwapAlgebra R D).toRingHom) =
      originalStageSwapMap R D :=
  specOverNativeAlgHom_spec _ _

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageSwapMap_nativeGround
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageSwapAlgebra_spec

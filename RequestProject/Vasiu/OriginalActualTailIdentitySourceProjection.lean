import RequestProject.Vasiu.OriginalActualTailOperationPackaging

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The actual identity-source section commutes with coefficient projection.
This is a scheme-map equality proved on both literal pullback projections. -/
/- Actual original-tail construction: original actual-tail operations, no group laws assumed. -/
set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM
open AbelianSchemeCore
open StandardModularUniversalProjectiveCurve
variable {O0 : Type} [CommRing O0] {b : ThreeDivisibleUnitDrinfeldLevel O0}
local instance originalActualTailIdentitySourceProjectionFullAlgebra :
    Algebra (actualStageRing O0 b) (originalPrescribedDrinfeldLimitRing O0) :=
  actualStageFullAlgebra O0 b
variable
  {X0 : Scheme} (p0 : X0 ⟶ Spec (.of (actualStageRing O0 b)))

def actualTailIdentityAmbientSection : Spec (.of (originalPrescribedDrinfeldLimitRing O0)) ⟶
    pullback (originalOperationStructure p0 .one)
      (Spec.map (CommRingCat.ofHom (originalPrescribedLevelToLimitRing O0 b))) :=
  pullback.lift (Spec.map (CommRingCat.ofHom (originalPrescribedLevelToLimitRing O0 b))) (𝟙 _) (by
    simp [originalOperationStructure])

theorem actualTailIdentityAmbientSection_projection
    (j : (Under b)ᵒᵖ) :
    actualTailIdentityAmbientSection p0 ≫
      actualTailBaseChangeProjection (originalOperationStructure p0 .one) j =
    (actualTailSpecCone O0 b).π.app j ≫ actualTailIdentitySourceSection p0 j := by
  apply pullback.hom_ext
  · simp only [Category.assoc,actualTailBaseChangeProjection_fst]
    change actualTailIdentityAmbientSection p0 ≫ pullback.fst _ _ =
      (actualTailSpecCone O0 b).π.app j ≫
        (actualTailIdentitySourceSection p0 j ≫ pullback.fst _ _)
    rw [show actualTailIdentityAmbientSection p0 ≫ pullback.fst _ _ =
        Spec.map (CommRingCat.ofHom (originalPrescribedLevelToLimitRing O0 b)) from pullback.lift_fst ..]
    rw [show actualTailIdentitySourceSection p0 j ≫ pullback.fst _ _ =
        (actualTailSpecStructure O0 b).app j from pullback.lift_fst ..]
    exact (actualTailSpecCone_structure_app j).symm
  · simp [actualTailIdentityAmbientSection,actualTailIdentitySourceSection,
      Category.assoc]

end VasiuICM
#print axioms VasiuICM.actualTailIdentityAmbientSection_projection

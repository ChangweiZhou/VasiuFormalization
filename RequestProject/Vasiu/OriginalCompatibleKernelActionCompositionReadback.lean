import RequestProject.Vasiu.OriginalCompatibleKernelLimitAction

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Opaque inverse-oriented projection readback for composing the actual limit
action with a group homomorphism. This helper changes no limit or scalar data. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]
variable {Γ : Type*} [Group Γ]
local instance compositionReadbackKernelGroup : Group (OriginalCompatibleThreeKernelGroup R) :=
  Subgroup.toGroup (originalCompatibleThreeKernelSubgroup R)
local instance compositionReadbackKernelDivisionMonoid :
    DivisionMonoid (OriginalCompatibleThreeKernelGroup R) :=
  @Group.toDivisionMonoid (OriginalCompatibleThreeKernelGroup R) (compositionReadbackKernelGroup R)

theorem originalCompatibleKernelLimitAction_comp_projection
    (ρ : Γ →* OriginalCompatibleThreeKernelGroup R) (g : Γ)
    (i : ThreeDivisibleUnitDrinfeldLevel R) :
    ((originalCompatibleKernelLimitAction R).comp ρ g).asIso.hom.left ≫
        originalPrescribedDrinfeldLimitProjection R i =
      originalPrescribedDrinfeldLimitProjection R i ≫
        originalReductionKernelMap R (i := (originalUnitDrinfeldLevelThree R).val)
          i.property (dvd_refl 3) (originalPrescribedDrinfeldAlgebra R i.val i.property)
          (originalCompatibleThreeKernelEval R i (ρ g⁻¹)) := by
  rw [map_inv ρ g]
  exact originalCompatibleKernelLimitAction_projection R (ρ g) i

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCompatibleKernelLimitAction_comp_projection

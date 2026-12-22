import RequestProject.Vasiu.OriginalPrescribedSwapLimitMap
import RequestProject.Vasiu.OriginalPrescribedStageSwapInvolution

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The actual exchanged-marking endomorphism of the SAME original limit
is involutive, hence an isomorphism. No full adelic action is asserted. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Opposite
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]

theorem originalPrescribedSwapLimitMap_involution :
    originalPrescribedSwapLimitMap R ≫ originalPrescribedSwapLimitMap R = 𝟙 _ := by
  apply (originalPrescribedDrinfeldLimitCone_isLimit R).hom_ext
  intro i
  change (originalPrescribedSwapLimitMap R ≫ originalPrescribedSwapLimitMap R) ≫
      originalPrescribedDrinfeldLimitProjection R i.unop =
    (𝟙 _) ≫ originalPrescribedDrinfeldLimitProjection R i.unop
  rw [Category.assoc,originalPrescribedSwapLimitMap_projection,
    originalPrescribedSwapLimitLeg,← Category.assoc,originalPrescribedSwapLimitMap_projection,
    originalPrescribedSwapLimitLeg,Category.assoc,originalStageSwapMap_involution,
    Category.comp_id,Category.id_comp]

def originalPrescribedSwapLimitIso :
    originalPrescribedDrinfeldLimitScheme R ≅ originalPrescribedDrinfeldLimitScheme R where
  hom := originalPrescribedSwapLimitMap R
  inv := originalPrescribedSwapLimitMap R
  hom_inv_id := originalPrescribedSwapLimitMap_involution R
  inv_hom_id := originalPrescribedSwapLimitMap_involution R

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedSwapLimitMap_involution
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedSwapLimitIso

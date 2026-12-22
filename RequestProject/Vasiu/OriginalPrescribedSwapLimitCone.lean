import RequestProject.Vasiu.OriginalPrescribedStageSwapCompatibility
import RequestProject.Vasiu.OriginalPrescribedDrinfeldAffineLimit

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The exchanged original markings define a genuine cone on the SAME
original affine-limit apex and the SAME original index diagram. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Opposite
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]

def originalPrescribedSwapLimitLeg (i : ThreeDivisibleUnitDrinfeldLevel R) :=
  originalPrescribedDrinfeldLimitProjection R i ≫
    originalStageSwapMap R (originalPrescribedDrinfeldAlgebra R i.val i.property)

theorem originalPrescribedSwapLimitLeg_compat
    {i j : ThreeDivisibleUnitDrinfeldLevel R} (h : i ≤ j) :
    originalPrescribedSwapLimitLeg R j ≫
      originalPrescribedDrinfeldTransitionMap R (show i.val ≤ j.val from h) i.property
        (originalPrescribedDrinfeldAlgebra R i.val i.property)
        (originalPrescribedDrinfeldAlgebra R j.val j.property) =
      originalPrescribedSwapLimitLeg R i := by
  rw [originalPrescribedSwapLimitLeg,Category.assoc,
    originalStageSwapMap_transition R h i.property,
    ← Category.assoc,originalPrescribedDrinfeldLimitProjection_compat R h]
  rfl

def originalPrescribedSwapLimitCone : Cone (originalPrescribedDrinfeldDiagram R) where
  pt := originalPrescribedDrinfeldLimitScheme R
  π := {
    app := fun i => originalPrescribedSwapLimitLeg R i.unop
    naturality := by
      intro i j f
      change originalPrescribedSwapLimitLeg R j.unop =
        originalPrescribedSwapLimitLeg R i.unop ≫ (originalPrescribedDrinfeldDiagram R).map f
      have hf : f = (homOfLE (leOfHom f.unop)).op := Subsingleton.elim _ _
      rw [hf,originalPrescribedDrinfeldDiagram_map]
      exact (originalPrescribedSwapLimitLeg_compat R (leOfHom f.unop)).symm }

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedSwapLimitLeg_compat
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedSwapLimitCone

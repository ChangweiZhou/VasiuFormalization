import RequestProject.Vasiu.OriginalActualTailOperations
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/- Actual original-tail construction. Actual refined carrier inherits properness and
smoothness from the produced original-stage model by literal base change. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM
open StandardModularUniversalProjectiveCurve
variable {O0 : Type} [CommRing O0] {b : ThreeDivisibleUnitDrinfeldLevel O0}
variable {X0 : Scheme} (p0 : X0 ⟶ Spec (.of (actualStageRing O0 b)))

theorem actualTailCarrier_isProper [IsProper p0] (j : (Under b)ᵒᵖ) :
    IsProper (pullback.snd p0 ((actualTailSpecStructure O0 b).app j)) := by
  infer_instance

theorem actualTailCarrier_smooth [Smooth p0] (j : (Under b)ᵒᵖ) :
    Smooth (pullback.snd p0 ((actualTailSpecStructure O0 b).app j)) := by
  infer_instance

/-- The carrier base is exactly the Spec of the original output index. -/
theorem actualTailCarrier_base (j : (Under b)ᵒᵖ) :
    (actualTailSpecDiagram O0 b).obj j = Spec (.of (actualStageRing O0 j.unop.right)) := rfl

theorem actualTailCarrier_above (j : (Under b)ᵒᵖ) : b ≤ j.unop.right := leOfHom j.unop.hom
end VasiuICM
#print axioms VasiuICM.actualTailCarrier_isProper
#print axioms VasiuICM.actualTailCarrier_smooth

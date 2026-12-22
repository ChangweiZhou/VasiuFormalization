import RequestProject.Vasiu.OriginalPrescribedSwapLimitMap

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Same-limit swap intertwining from literal finite squares. This receiver
is purely categorical; the arithmetic application produces its prerequisite. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Opposite
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]

theorem originalSwapLimit_intertwining
    (α β : originalPrescribedDrinfeldLimitScheme R ⟶ originalPrescribedDrinfeldLimitScheme R)
    (a b : ∀ i : ThreeDivisibleUnitDrinfeldLevel R,
      (originalPrescribedDrinfeldDiagram R).obj (op i) ⟶ (originalPrescribedDrinfeldDiagram R).obj (op i))
    (hα : ∀ i, α ≫ originalPrescribedDrinfeldLimitProjection R i =
      originalPrescribedDrinfeldLimitProjection R i ≫ a i)
    (hβ : ∀ i, β ≫ originalPrescribedDrinfeldLimitProjection R i =
      originalPrescribedDrinfeldLimitProjection R i ≫ b i)
    (hfinite : ∀ i, a i ≫ originalStageSwapMap R
      (originalPrescribedDrinfeldAlgebra R i.val i.property) =
      originalStageSwapMap R (originalPrescribedDrinfeldAlgebra R i.val i.property) ≫ b i) :
    α ≫ originalPrescribedSwapLimitMap R = originalPrescribedSwapLimitMap R ≫ β := by
  apply (originalPrescribedDrinfeldLimitCone_isLimit R).hom_ext
  intro i
  change (α ≫ originalPrescribedSwapLimitMap R) ≫ originalPrescribedDrinfeldLimitProjection R i.unop =
    (originalPrescribedSwapLimitMap R ≫ β) ≫ originalPrescribedDrinfeldLimitProjection R i.unop
  simp only [Category.assoc, originalPrescribedSwapLimitMap_projection,
    originalPrescribedSwapLimitLeg, hα, hβ]
  rw [← Category.assoc, hα, Category.assoc, hfinite]
  simpa only [Category.assoc, originalPrescribedSwapLimitLeg] using!
    congrArg (fun f => f ≫ b i.unop) (originalPrescribedSwapLimitMap_projection R i.unop).symm

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalSwapLimit_intertwining

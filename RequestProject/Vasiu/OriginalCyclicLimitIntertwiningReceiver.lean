import RequestProject.Vasiu.OriginalCyclicOutgoingLimitMap

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! SAME-limit intertwining from literal finite-stage squares. The finite
squares are explicit prerequisites, not asserted by this receiver. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Opposite
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (d : ℕ) (hd : 2 ≤ d) (hu : IsUnit (d : CoordinateRing R))

theorem originalCyclicLimit_intertwining
    (α β : originalPrescribedDrinfeldLimitScheme R ⟶ originalPrescribedDrinfeldLimitScheme R)
    (a b : ∀ i : ThreeDivisibleUnitDrinfeldLevel R,
      (originalPrescribedDrinfeldDiagram R).obj (op i) ⟶ (originalPrescribedDrinfeldDiagram R).obj (op i))
    (hα : ∀ i, α ≫ originalPrescribedDrinfeldLimitProjection R i =
      originalPrescribedDrinfeldLimitProjection R i ≫ a i)
    (hβ : ∀ i, β ≫ originalPrescribedDrinfeldLimitProjection R i =
      originalPrescribedDrinfeldLimitProjection R i ≫ b i)
    (hfinite : ∀ i, a (originalThreeLevelDegreeRaise R d hd hu i) ≫
      originalCyclicRaisedStageMap R d hd hu i = originalCyclicRaisedStageMap R d hd hu i ≫ b i) :
    α ≫ originalCyclicOutgoingLimitMap R d hd hu =
      originalCyclicOutgoingLimitMap R d hd hu ≫ β := by
  apply (originalPrescribedDrinfeldLimitCone_isLimit R).hom_ext
  intro i
  change (α ≫ originalCyclicOutgoingLimitMap R d hd hu) ≫ originalPrescribedDrinfeldLimitProjection R i.unop =
    (originalCyclicOutgoingLimitMap R d hd hu ≫ β) ≫ originalPrescribedDrinfeldLimitProjection R i.unop
  simp only [Category.assoc,originalCyclicOutgoingLimitMap_projection,originalCyclicOutgoingLimitLeg,hβ]
  rw [← Category.assoc, hα, Category.assoc, hfinite]
  simpa only [Category.assoc, originalCyclicOutgoingLimitLeg] using!
    congrArg (fun f => f ≫ b i.unop)
      (originalCyclicOutgoingLimitMap_projection R d hd hu i.unop).symm

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicLimit_intertwining

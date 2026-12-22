import RequestProject.Vasiu.OriginalCyclicRaisedStageMaps
import RequestProject.Vasiu.OriginalPrescribedDrinfeldAffineLimit

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The actual outgoing cone on the SAME original affine-limit apex. Its
legs use degree-raised stages and genuine proved outgoing transition squares. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Opposite
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R] [IsNoetherianRing R]
variable (d : ℕ) (hd : 2 ≤ d) (hu : IsUnit (d : CoordinateRing R))

def originalCyclicOutgoingLimitLeg (i : ThreeDivisibleUnitDrinfeldLevel R) :
    originalPrescribedDrinfeldLimitScheme R ⟶
      Spec (.of (originalPrescribedDrinfeldAlgebra R i.val i.property).carrier) :=
  originalPrescribedDrinfeldLimitProjection R (originalThreeLevelDegreeRaise R d hd hu i) ≫
    originalCyclicRaisedStageMap R d hd hu i

theorem originalCyclicOutgoingLimitLeg_compat
    {i j : ThreeDivisibleUnitDrinfeldLevel R} (h : i ≤ j) :
    originalCyclicOutgoingLimitLeg R d hd hu j ≫
      originalPrescribedDrinfeldTransitionMap R (show i.val ≤ j.val from h) i.property
        (originalPrescribedDrinfeldAlgebra R i.val i.property)
        (originalPrescribedDrinfeldAlgebra R j.val j.property) =
      originalCyclicOutgoingLimitLeg R d hd hu i := by
  rw [originalCyclicOutgoingLimitLeg,Category.assoc,originalCyclicRaisedStageMap_compat R d hd hu h,
    ← Category.assoc,originalPrescribedDrinfeldLimitProjection_compat R
      (originalThreeLevelDegreeRaise_monotone R d hd hu h)]
  rfl

def originalCyclicOutgoingLimitCone : Cone (originalPrescribedDrinfeldDiagram R) where
  pt := originalPrescribedDrinfeldLimitScheme R
  π := {
    app := fun i => originalCyclicOutgoingLimitLeg R d hd hu i.unop
    naturality := by
      intro i j f
      change originalCyclicOutgoingLimitLeg R d hd hu j.unop =
        originalCyclicOutgoingLimitLeg R d hd hu i.unop ≫ (originalPrescribedDrinfeldDiagram R).map f
      have hf : f = (homOfLE (leOfHom f.unop)).op := Subsingleton.elim _ _
      rw [hf,originalPrescribedDrinfeldDiagram_map]
      exact (originalCyclicOutgoingLimitLeg_compat R d hd hu (leOfHom f.unop)).symm }

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicOutgoingLimitLeg_compat
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicOutgoingLimitCone

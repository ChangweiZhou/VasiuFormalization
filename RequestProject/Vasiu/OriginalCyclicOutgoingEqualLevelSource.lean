import RequestProject.Vasiu.OriginalCyclicOutgoingTransitionSquare
import RequestProject.Vasiu.OriginalPrescribedDrinfeldTransitionLaws

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Equal-level source refinement with the SAME target. This follows from
the produced outgoing square, not from casts between chosen stage algebras. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  {a b i : UnitDrinfeldLevel R} (hab : a ≤ b) (hthreeA : 3 ∣ a.val)
  (D : OriginalPrescribedDrinfeldAlgebra R a) (E : OriginalPrescribedDrinfeldAlgebra R b)
  (F : OriginalPrescribedDrinfeldAlgebra R i)
  (d N : ℕ) [NeZero d] [NeZero N] (hd : 2 ≤ d)
  (ha : a.val=d*(3*N)) (hb : b.val=d*(3*N))
  (hi : i.val=3*N) (hthreeI : 3 ∣ i.val)

include hthreeI in
theorem originalCyclicOutgoingMap_equalLevelSource :
    originalCyclicOutgoingMap R E d N hd hb F hi =
    originalPrescribedDrinfeldTransitionMap R hab hthreeA D E ≫
      originalCyclicOutgoingMap R D d N hd ha F hi := by
  have h := originalCyclicOutgoingMap_transition_square R hab hthreeA D E F F
    d N N hd ha hb hi hi (le_refl i) hthreeI
  rw [originalPrescribedDrinfeldTransitionMap_refl, Category.comp_id] at h
  exact h

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicOutgoingMap_equalLevelSource

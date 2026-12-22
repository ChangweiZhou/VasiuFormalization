import RequestProject.Vasiu.OriginalCyclicComplementaryFiniteSquare
import RequestProject.Vasiu.OriginalDegreeRaisedCyclicDoubleIndex
import RequestProject.Vasiu.OriginalCyclicLimitInverseOfFiniteRelation

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The actual complementary finite quotient square supplies the exact
finite relation required by the SAME-limit inverse receiver. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (d : ℕ) (hd : 2 ≤ d) (hu : IsUnit (d : CoordinateRing R))

theorem originalCyclicSwapFiniteRelation_produced :
    OriginalCyclicSwapFiniteRelation R d hd hu := by
  intro i
  letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0<2) hd)⟩
  letI := originalThreeLevel_div_three_neZero R i
  let k := originalThreeLevelDegreeRaise R d hd hu i
  let j := originalThreeLevelDegreeRaise R d hd hu k
  have h := originalCyclicComplementary_finiteSquare R
    (originalPrescribedDrinfeldAlgebra R j.val j.property)
    (originalPrescribedDrinfeldAlgebra R k.val k.property)
    d (i.val.val/3) hd
    (originalThreeLevelDegreeRaise_doubleCyclicIndex R d hd hu i)
    (originalThreeLevelDegreeRaise_middleIndex R d hd hu i)
    (originalPrescribedDrinfeldAlgebra R i.val i.property)
    (originalThreeLevel_eq_three_mul_div R i)
    (le_trans (originalThreeLevel_le_degreeRaise R d hd hu i)
      (originalThreeLevel_le_degreeRaise R d hd hu k)) i.property
  simpa only [originalCyclicRaisedStageMap,originalThreeLevelDegreeRaise_div_three,k,j] using! h

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicSwapFiniteRelation_produced

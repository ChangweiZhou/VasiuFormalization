import RequestProject.Vasiu.OriginalThreeDivisibleDegreeRaise
import RequestProject.Vasiu.OriginalCyclicOutgoingTransitionSquare

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual outgoing morphisms from degree-raised ORIGINAL stages, with their
proved divisibility compatibility and original-ground square. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R] [IsNoetherianRing R]
variable (d : ℕ) (hd : 2 ≤ d) (hu : IsUnit (d : CoordinateRing R))

def originalCyclicRaisedStageMap (i : ThreeDivisibleUnitDrinfeldLevel R) :
    Spec (.of (originalPrescribedDrinfeldAlgebra R
      (originalThreeLevelDegreeRaise R d hd hu i).val
      (originalThreeLevelDegreeRaise R d hd hu i).property).carrier) ⟶
    Spec (.of (originalPrescribedDrinfeldAlgebra R i.val i.property).carrier) := by
  letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) hd)⟩
  letI := originalThreeLevel_div_three_neZero R i
  exact originalCyclicOutgoingMap R
    (originalPrescribedDrinfeldAlgebra R (originalThreeLevelDegreeRaise R d hd hu i).val
      (originalThreeLevelDegreeRaise R d hd hu i).property)
    d (i.val.val/3) hd (originalThreeLevelDegreeRaise_cyclicIndex R d hd hu i)
    (originalPrescribedDrinfeldAlgebra R i.val i.property)
    (originalThreeLevel_eq_three_mul_div R i)

theorem originalCyclicRaisedStageMap_compat
    {i j : ThreeDivisibleUnitDrinfeldLevel R} (h : i ≤ j) :
    originalCyclicRaisedStageMap R d hd hu j ≫
      originalPrescribedDrinfeldTransitionMap R (show i.val ≤ j.val from h) i.property
        (originalPrescribedDrinfeldAlgebra R i.val i.property)
        (originalPrescribedDrinfeldAlgebra R j.val j.property) =
    originalPrescribedDrinfeldTransitionMap R
      (show (originalThreeLevelDegreeRaise R d hd hu i).val ≤
        (originalThreeLevelDegreeRaise R d hd hu j).val from
        originalThreeLevelDegreeRaise_monotone R d hd hu h)
      (originalThreeLevelDegreeRaise R d hd hu i).property
      (originalPrescribedDrinfeldAlgebra R (originalThreeLevelDegreeRaise R d hd hu i).val
        (originalThreeLevelDegreeRaise R d hd hu i).property)
      (originalPrescribedDrinfeldAlgebra R (originalThreeLevelDegreeRaise R d hd hu j).val
        (originalThreeLevelDegreeRaise R d hd hu j).property) ≫
      originalCyclicRaisedStageMap R d hd hu i := by
  letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) hd)⟩
  letI := originalThreeLevel_div_three_neZero R i
  letI := originalThreeLevel_div_three_neZero R j
  exact originalCyclicOutgoingMap_transition_square R
    (originalThreeLevelDegreeRaise_monotone R d hd hu h)
    (originalThreeLevelDegreeRaise R d hd hu i).property
    (originalPrescribedDrinfeldAlgebra R (originalThreeLevelDegreeRaise R d hd hu i).val
      (originalThreeLevelDegreeRaise R d hd hu i).property)
    (originalPrescribedDrinfeldAlgebra R (originalThreeLevelDegreeRaise R d hd hu j).val
      (originalThreeLevelDegreeRaise R d hd hu j).property)
    (originalPrescribedDrinfeldAlgebra R i.val i.property)
    (originalPrescribedDrinfeldAlgebra R j.val j.property)
    d (i.val.val/3) (j.val.val/3) hd
    (originalThreeLevelDegreeRaise_cyclicIndex R d hd hu i)
    (originalThreeLevelDegreeRaise_cyclicIndex R d hd hu j)
    (originalThreeLevel_eq_three_mul_div R i) (originalThreeLevel_eq_three_mul_div R j)
    h i.property

theorem originalCyclicRaisedStageMap_ground (i : ThreeDivisibleUnitDrinfeldLevel R) :
    originalCyclicRaisedStageMap R d hd hu i ≫
      (originalPrescribedDrinfeldAlgebra R i.val i.property).baseMap ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (CoordinateRing R))) =
    (originalPrescribedDrinfeldAlgebra R (originalThreeLevelDegreeRaise R d hd hu i).val
      (originalThreeLevelDegreeRaise R d hd hu i).property).baseMap ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (CoordinateRing R))) := by
  letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) hd)⟩
  letI := originalThreeLevel_div_three_neZero R i
  exact originalCyclicOutgoingMap_ground R
    (originalPrescribedDrinfeldAlgebra R (originalThreeLevelDegreeRaise R d hd hu i).val
      (originalThreeLevelDegreeRaise R d hd hu i).property)
    d (i.val.val/3) hd (originalThreeLevelDegreeRaise_cyclicIndex R d hd hu i)
    (originalPrescribedDrinfeldAlgebra R i.val i.property)
    (originalThreeLevel_eq_three_mul_div R i)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicRaisedStageMap_compat
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicRaisedStageMap_ground

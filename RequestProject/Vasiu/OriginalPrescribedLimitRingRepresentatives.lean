import RequestProject.Vasiu.OriginalPrescribedDrinfeldAffineLimit
import Mathlib.Algebra.Category.Ring.FilteredColimits

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual representatives in the literal original coordinate-ring colimit,
including representatives above any prescribed original index. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]

def originalPrescribedLevelToLimitRing (i : ThreeDivisibleUnitDrinfeldLevel R) :
    (originalPrescribedDrinfeldAlgebra R i.val i.property).carrier →+*
      originalPrescribedDrinfeldLimitRing R :=
  (colimit.ι (originalPrescribedDrinfeldRingDiagram R) i).hom

theorem originalPrescribedLevelToLimitRing_transition
    {i j : ThreeDivisibleUnitDrinfeldLevel R} (h : i ≤ j)
    (a : (originalPrescribedDrinfeldAlgebra R i.val i.property).carrier) :
    originalPrescribedLevelToLimitRing R j
      ((originalPrescribedDrinfeldRingDiagram R).map (homOfLE h) a) =
      originalPrescribedLevelToLimitRing R i a := by
  exact congrArg
    (fun f : (originalPrescribedDrinfeldRingDiagram R).obj i ⟶
      colimit (originalPrescribedDrinfeldRingDiagram R) => f a)
    (colimit.w (originalPrescribedDrinfeldRingDiagram R) (homOfLE h))

theorem originalPrescribedLimitRing_exists_representative
    (x : originalPrescribedDrinfeldLimitRing R) :
    ∃ i a, originalPrescribedLevelToLimitRing R i a = x := by
  exact Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (forget CommRingCat)
      (colimit.isColimit (originalPrescribedDrinfeldRingDiagram R))) x

theorem originalPrescribedLimitRing_exists_representative_above
    (i : ThreeDivisibleUnitDrinfeldLevel R) (x : originalPrescribedDrinfeldLimitRing R) :
    ∃ j, i ≤ j ∧ ∃ a, originalPrescribedLevelToLimitRing R j a = x := by
  obtain ⟨k,a,ha⟩ := originalPrescribedLimitRing_exists_representative R x
  obtain ⟨j,hij,hkj⟩ := exists_ge_ge i k
  refine ⟨j,hij,(originalPrescribedDrinfeldRingDiagram R).map (homOfLE hkj) a,?_⟩
  exact (originalPrescribedLevelToLimitRing_transition R hkj a).trans ha

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedLimitRing_exists_representative
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedLimitRing_exists_representative_above

import RequestProject.Vasiu.OriginalPrescribedDrinfeldTransitionGeometricLift
import RequestProject.Vasiu.SurjectiveOfAlgebraicClosedAffineSpecializations

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual surjectivity of original prescribed divisibility transitions.
Every given lower geometric point has a produced upper point mapping to it. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]

theorem originalPrescribedDrinfeldTransitionMap_surjective
    {i j : UnitDrinfeldLevel R} (hij : i ≤ j) (hthree : 3 ∣ i.val)
    (D : OriginalPrescribedDrinfeldAlgebra R i) (E : OriginalPrescribedDrinfeldAlgebra R j) :
    Surjective (originalPrescribedDrinfeldTransitionMap R hij hthree D E) := by
  apply surjective_of_algClosed_relativeSpecializations
    (originalPrescribedDrinfeldTransitionMap R hij hthree D E) D.baseMap
  intro K hK hclosed hscalar u hu
  exact originalPrescribedDrinfeldTransition_geometric_lift R K hij hthree D E u hu

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedDrinfeldTransitionMap_surjective

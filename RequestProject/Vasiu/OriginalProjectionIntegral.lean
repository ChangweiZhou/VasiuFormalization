import RequestProject.Vasiu.OriginalPrescribedLimitIntegral

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/- Integrality of the literal original level projection,
obtained by separated postcomposition cancellation from its actual base map. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]

theorem originalPrescribedDrinfeldLimitProjection_integral
    (i : ThreeDivisibleUnitDrinfeldLevel R) :
    IsIntegralHom (originalPrescribedDrinfeldLimitProjection R i) := by
  let D := originalPrescribedDrinfeldAlgebra R i.val i.property
  letI : IsSeparated D.baseMap := by
    rw [D.baseMap_eq_spec]
    infer_instance
  letI : IsIntegralHom (originalPrescribedDrinfeldLimitProjection R i ≫ D.baseMap) := by
    change IsIntegralHom (originalPrescribedDrinfeldLimitProjection R i ≫
      (originalPrescribedDrinfeldAlgebra R i.val i.property).baseMap)
    rw [originalPrescribedDrinfeldLimitProjection_over]
    exact originalPrescribedDrinfeldLimitBase_integral R
  exact IsIntegralHom.of_comp (originalPrescribedDrinfeldLimitProjection R i) D.baseMap

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedDrinfeldLimitProjection_integral

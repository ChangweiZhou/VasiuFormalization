import RequestProject.Vasiu.OriginalSaturatedCanonicalPairCompatibility

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R] (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens)

def originalControlledFullOpen : (originalPrescribedDrinfeldLimitScheme R).Opens :=
  originalPrescribedDrinfeldLimitProjection R i ⁻¹ᵁ originalSaturatedStageOpen R i O

theorem originalControlledFullOpen_subset : originalControlledFullOpen R i O ≤ O :=
  integralSaturatedOpen_preimage_subset
    (originalPrescribedLevelToLimitRing R i) (originalLevelToLimitRing_integral R i) O

/-- The genuine inclusion nu of the controlled full open into the original open. -/
def originalControlledFullInclusion : (originalControlledFullOpen R i O).toScheme ⟶ O.toScheme :=
  (originalPrescribedDrinfeldLimitScheme R).homOfLE (originalControlledFullOpen_subset R i O)

theorem originalControlledFullInclusion_fac :
    originalControlledFullInclusion R i O ≫ O.ι = (originalControlledFullOpen R i O).ι :=
  Scheme.homOfLE_ι _ _

end VasiuICM.StandardModularUniversalProjectiveCurve

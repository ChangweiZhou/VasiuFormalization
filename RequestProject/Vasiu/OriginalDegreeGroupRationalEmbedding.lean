import RequestProject.Vasiu.OriginalPositiveDegreeRationalUnits
import RequestProject.Vasiu.InjectiveGroupCompletionLift
import Mathlib.Algebra.Group.Subgroup.Ker

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Faithful arithmetic realization of the degree group in its actual
rational image subgroup. No equality with all rational units is asserted. -/
noncomputable section
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]

def originalDegreeGroupRationalHom :
    Algebra.GrothendieckGroup (originalInvertiblePositiveDegrees R) →* ℚˣ :=
  Algebra.GrothendieckGroup.lift (originalPositiveDegreeRationalHom R)

theorem originalDegreeGroupRationalHom_injective :
    Function.Injective (originalDegreeGroupRationalHom R) :=
  groupCompletionLift_injective (originalPositiveDegreeRationalHom R)
    (originalPositiveDegreeRationalHom_injective R)

theorem originalDegreeGroupRationalHom_of (a : originalInvertiblePositiveDegrees R) :
    originalDegreeGroupRationalHom R (Algebra.GrothendieckGroup.of a) =
      originalPositiveDegreeRationalHom R a := by
  have h := congrArg (fun k : originalInvertiblePositiveDegrees R →* ℚˣ => k a)
    (Algebra.GrothendieckGroup.lift.symm_apply_apply (originalPositiveDegreeRationalHom R))
  exact h

theorem originalDegreeGroupRationalHom_fraction (a b : originalInvertiblePositiveDegrees R) :
    (originalDegreeGroupRationalHom R
      (Algebra.GrothendieckGroup.of a / Algebra.GrothendieckGroup.of b) : ℚ) =
      (a.val : ℚ)/(b.val : ℚ) := by
  rw [map_div,originalDegreeGroupRationalHom_of,originalDegreeGroupRationalHom_of]
  rfl

def originalDegreeRationalImage : Subgroup ℚˣ := (originalDegreeGroupRationalHom R).range

def originalDegreeRationalImageEquiv :
    Algebra.GrothendieckGroup (originalInvertiblePositiveDegrees R) ≃* originalDegreeRationalImage R :=
  MonoidHom.ofInjective (originalDegreeGroupRationalHom_injective R)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalDegreeGroupRationalHom_injective
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalDegreeGroupRationalHom_fraction
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalDegreeRationalImageEquiv

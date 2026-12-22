import RequestProject.Vasiu.OriginalInvertiblePositiveDegrees
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.GroupWithZero.Units.Basic

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The actual positive degree monoid embeds in rational units by its
literal natural value. No rational image-surjectivity is asserted. -/
noncomputable section
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]

def originalPositiveDegreeRationalUnit (a : originalInvertiblePositiveDegrees R) : ℚˣ :=
  Units.mk0 (a.val : ℚ) (by exact_mod_cast (Nat.ne_of_gt a.property.1))

def originalPositiveDegreeRationalHom : originalInvertiblePositiveDegrees R →* ℚˣ where
  toFun := originalPositiveDegreeRationalUnit R
  map_one' := by apply Units.ext; change ((1 : ℕ) : ℚ)=1; exact Nat.cast_one
  map_mul' a b := by apply Units.ext; change ((a.val*b.val : ℕ) : ℚ)=(a.val : ℚ)*(b.val : ℚ); exact Nat.cast_mul _ _

@[simp] theorem originalPositiveDegreeRationalHom_val (a : originalInvertiblePositiveDegrees R) :
    (originalPositiveDegreeRationalHom R a : ℚ) = a.val := rfl

theorem originalPositiveDegreeRationalHom_injective :
    Function.Injective (originalPositiveDegreeRationalHom R) := by
  intro a b h
  apply Subtype.ext
  have hv := congrArg (fun u : ℚˣ => (u : ℚ)) h
  change (a.val : ℚ)=(b.val : ℚ) at hv
  exact_mod_cast hv

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPositiveDegreeRationalHom_injective

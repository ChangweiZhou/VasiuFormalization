import Mathlib.Algebra.Ring.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Two-point interpolation along a literal idempotent. -/
namespace VasiuICM
variable {R S : Type*} [CommRing R] [CommRing S]

def idempotentPairInterpolation (φ : R →+* S) (e : S) (he : e * e = e) :
    R × R →+* S where
  toFun z := φ z.1 * (1 - e) + φ z.2 * e
  map_zero' := by simp
  map_one' := by simp
  map_add' z w := by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring
  map_mul' z w := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
    linear_combination -(φ z.1 - φ z.2) * (φ w.1 - φ w.2) * he

@[simp] theorem idempotentPairInterpolation_apply
    (φ : R →+* S) (e : S) (he : e * e = e) (z : R × R) :
    idempotentPairInterpolation φ e he z = φ z.1 * (1 - e) + φ z.2 * e := rfl

@[simp] theorem idempotentPairInterpolation_diagonal
    (φ : R →+* S) (e : S) (he : e * e = e) (r : R) :
    idempotentPairInterpolation φ e he (r, r) = φ r := by
  rw [idempotentPairInterpolation_apply]
  ring

#print axioms idempotentPairInterpolation
end VasiuICM

import RequestProject.Vasiu.RationalAwayIntegralDenominator
import Mathlib.Algebra.Order.Field.Rat

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-! Positive rational units with no excluded-prime numerator or denominator
factor are rigid under integrality at every original away place. -/
noncomputable section
namespace VasiuICM

theorem rationalAway_positive_integral_unit_eq_one (p : ℕ) (hp : p.Prime)
    (r : ℚ) (hr : 0 < r)
    (hden : Nat.Coprime r.den p) (hnum : Nat.Coprime r.num.natAbs p)
    (hint : ∀ v : RationalAwayFromPPlaces p,
      algebraMap ℚ (v.val.adicCompletion ℚ) r ∈ v.val.adicCompletionIntegers ℚ)
    (hinv : ∀ v : RationalAwayFromPPlaces p,
      algebraMap ℚ (v.val.adicCompletion ℚ) r⁻¹ ∈ v.val.adicCompletionIntegers ℚ) : r = 1 := by
  have hd := rationalAway_integral_den_eq_one p hp r hden hint
  have hdinv : Nat.Coprime (r⁻¹).den p := by
    rwa [Rat.den_inv_of_ne_zero hr.ne']
  have hn := rationalAway_integral_den_eq_one p hp r⁻¹ hdinv hinv
  rw [Rat.den_inv_of_ne_zero hr.ne'] at hn
  have hpos : 0 < r.num := Rat.num_pos.mpr hr
  have hnum1 : r.num = 1 := by
    have habs := Int.natAbs_of_nonneg hpos.le
    rw [hn] at habs
    exact habs.symm
  calc
    r = (r.num : ℚ) / r.den := r.num_div_den.symm
    _ = 1 := by rw [hnum1, hd]; norm_num

end VasiuICM
#print axioms VasiuICM.rationalAway_positive_integral_unit_eq_one

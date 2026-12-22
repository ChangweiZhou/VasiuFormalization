import RequestProject.Vasiu.RationalLocalNatUnit
import RequestProject.Vasiu.RationalLocalIntegerDivisibility

/-! Patch a natural representative to a genuine unit: retain d at primes
of N and choose 1 elsewhere, on the SAME away integral product. -/
-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000
-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace VasiuICM

def rationalAwayIntegralUnitPatch (p N d : ℕ) : RationalAwayFromPIntegralProduct p :=
  fun v => if (Rat.HeightOneSpectrum.primesEquiv v.val).val ∣ N
    then (d : v.val.adicCompletionIntegers ℚ) else 1

theorem rationalAwayIntegralUnitPatch_isUnit (p N d : ℕ) (hd : Nat.Coprime d N) :
    IsUnit (rationalAwayIntegralUnitPatch p N d) := by
  classical
  have hl : ∀ v : RationalAwayFromPPlaces p,
      IsUnit (rationalAwayIntegralUnitPatch p N d v) := by
    intro v
    dsimp only [rationalAwayIntegralUnitPatch]
    split_ifs with h
    · exact rationalLocal_nat_isUnit v.val d (hd.coprime_dvd_right h)
    · exact isUnit_one
  choose u hu using hl
  refine ⟨{ val := rationalAwayIntegralUnitPatch p N d
            inv := fun v => (u v).inv
            val_inv := ?_
            inv_val := ?_ }, rfl⟩
  · funext v
    change rationalAwayIntegralUnitPatch p N d v * (u v).inv = 1
    rw [← hu v]
    exact (u v).val_inv
  · funext v
    change (u v).inv * rationalAwayIntegralUnitPatch p N d v = 1
    rw [← hu v]
    exact (u v).inv_val

theorem rationalAwayIntegralUnitPatch_sub_dvd (p N d : ℕ) (hN : N ≠ 0) :
    (N : RationalAwayFromPIntegralProduct p) ∣
      rationalAwayIntegralUnitPatch p N d - (d : RationalAwayFromPIntegralProduct p) := by
  classical
  have hl : ∀ v : RationalAwayFromPPlaces p,
      (N : v.val.adicCompletionIntegers ℚ) ∣ rationalAwayIntegralUnitPatch p N d v - (d : v.val.adicCompletionIntegers ℚ) := by
    intro v
    apply rationalLocal_nat_dvd_of_primary_dvd v.val N hN
    by_cases hq : (Rat.HeightOneSpectrum.primesEquiv v.val).val ∣ N
    · simp only [rationalAwayIntegralUnitPatch,if_pos hq,sub_self]
      exact dvd_zero _
    · rw [Nat.factorization_eq_zero_of_not_dvd hq,pow_zero]
      exact one_dvd _
  choose y hy using hl
  exact ⟨y,funext hy⟩

end VasiuICM
#print axioms VasiuICM.rationalAwayIntegralUnitPatch_isUnit
#print axioms VasiuICM.rationalAwayIntegralUnitPatch_sub_dvd

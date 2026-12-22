import RequestProject.Vasiu.PadicPowerDivisibilitySeparation
import RequestProject.Vasiu.RationalAwayPlacePrimeCoprime

/-! Actual away integral-product elements are detected by the integer levels
3*q^k at every original away place. No profinite/adelic equivalence is assumed. -/
-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000
-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open IsDedekindDomain
namespace VasiuICM

theorem rationalAwayIntegral_power_divisibility_separated (p : ℕ)
    (x : RationalAwayFromPIntegralProduct p)
    (h : ∀ (v : RationalAwayFromPPlaces p) (k : ℕ),
      ((3 * (Rat.HeightOneSpectrum.primesEquiv v.val).val^k : ℕ) :
        RationalAwayFromPIntegralProduct p) ∣ x) : x = 0 := by
  funext v
  let q := Rat.HeightOneSpectrum.primesEquiv v.val
  letI : Fact q.val.Prime := ⟨q.property⟩
  letI : Algebra ℤ (v.val.adicCompletionIntegers ℚ) := Ring.toIntAlgebra _
  let e := Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v.val
  apply padicPower_dvd_separated e.toRingEquiv (x v)
  intro k
  obtain ⟨y,hy⟩ := h v k
  refine ⟨(3 : v.val.adicCompletionIntegers ℚ) * y v,?_⟩
  have he := congrFun hy v
  change x v = ((3 * q.val^k : ℕ) : v.val.adicCompletionIntegers ℚ) * y v at he
  rw [he,Nat.cast_mul,Nat.cast_pow]
  ring

end VasiuICM
#print axioms VasiuICM.rationalAwayIntegral_power_divisibility_separated

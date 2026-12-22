import RequestProject.Vasiu.RationalAwayPrimePowerKernel
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Nat.Factorization.Basic

/-! At an actual rational local integer ring, the q-primary part of N controls
N-divisibility: every other prime factor is a native local unit. -/
-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000
-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open IsDedekindDomain
namespace VasiuICM

theorem rationalLocal_nat_dvd_of_primary_dvd (v : HeightOneSpectrum ℤ)
    (N : ℕ) (hN : N ≠ 0) (x : v.adicCompletionIntegers ℚ)
    (h : ((Rat.HeightOneSpectrum.primesEquiv v).val : v.adicCompletionIntegers ℚ)^
      (N.factorization (Rat.HeightOneSpectrum.primesEquiv v).val) ∣ x) :
    (N : v.adicCompletionIntegers ℚ) ∣ x := by
  classical
  have hd : ∀ q : N.primeFactors,
      ((q.val ^ N.factorization q.val : ℕ) : v.adicCompletionIntegers ℚ) ∣ x := by
    intro q
    by_cases hq : q.val = (Rat.HeightOneSpectrum.primesEquiv v).val
    · simpa only [hq,Nat.cast_pow] using! h
    · let r : Nat.Primes := ⟨q.val,Nat.prime_of_mem_primeFactors q.property⟩
      have hv : v ≠ rationalPrimePlace r := by
        intro he
        have hh := congrArg Rat.HeightOneSpectrum.primesEquiv he
        rw [rationalPrimePlace,Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply] at hh
        exact hq (congrArg Subtype.val hh).symm
      have hu := (rationalLocal_prime_isUnit r v hv).pow (N.factorization q.val)
      simpa only [r,Nat.cast_pow] using! (hu.dvd :
        (r.val : v.adicCompletionIntegers ℚ)^(N.factorization q.val) ∣ x)
  have hc : Pairwise (Function.onFun IsCoprime
      (fun q : N.primeFactors => ((q.val ^ N.factorization q.val : ℕ) : v.adicCompletionIntegers ℚ))) := by
    intro q r hqr
    exact (N.pairwise_coprime_pow_primeFactors_factorization hqr).cast
  have hh := Fintype.prod_dvd_of_coprime hc hd
  rw [← Nat.cast_prod,← N.prod_pow_primeFactors_factorization hN] at hh
  exact hh

end VasiuICM
#print axioms VasiuICM.rationalLocal_nat_dvd_of_primary_dvd

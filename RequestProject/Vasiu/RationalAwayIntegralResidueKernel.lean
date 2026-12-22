import RequestProject.Vasiu.RationalAwayIntegralResidue
import RequestProject.Vasiu.RationalAwayPrimePowerKernel
import Mathlib.RingTheory.Coprime.Lemmas

/-! Exact kernel of the original away-integral CRT residue: N times the
same integral product, with no additional completion or topology premise. -/
-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace VasiuICM

theorem rationalAwayIntegralResidue_eq_zero_iff_dvd (p : ℕ) (hp : p.Prime)
    (N : ℕ) (hN : N ≠ 0) (hNp : Nat.Coprime N p)
    (x : RationalAwayFromPIntegralProduct p) :
    rationalAwayIntegralResidue p hp N hN hNp x = 0 ↔
      (N : RationalAwayFromPIntegralProduct p) ∣ x := by
  classical
  constructor
  · intro hx
    have hd : ∀ q : N.primeFactors,
        ((q.val ^ N.factorization q.val : ℕ) : RationalAwayFromPIntegralProduct p) ∣ x := by
      intro q
      have hq := rationalAwayIntegralResidue_component p hp N hN hNp x q
      rw [hx,map_zero] at hq
      have h := rationalAwayIntegralPrimePowerResidue_zero_dvd p hp
        (rationalResidueFactorPrime N q)
        (rationalResidueFactorPrime_ne p hp N hNp q) (N.factorization q.val) x hq.symm
      simpa only [rationalResidueFactorPrime,Nat.cast_pow] using! h
    have hc : Pairwise (Function.onFun IsCoprime
        (fun q : N.primeFactors =>
          ((q.val ^ N.factorization q.val : ℕ) : RationalAwayFromPIntegralProduct p))) := by
      intro q r hqr
      exact (N.pairwise_coprime_pow_primeFactors_factorization hqr).cast
    have h := Fintype.prod_dvd_of_coprime hc hd
    rw [← Nat.cast_prod,← N.prod_pow_primeFactors_factorization hN] at h
    exact h
  · rintro ⟨y,rfl⟩
    simp only [map_mul,map_natCast,ZMod.natCast_self,zero_mul]

end VasiuICM
#print axioms VasiuICM.rationalAwayIntegralResidue_eq_zero_iff_dvd

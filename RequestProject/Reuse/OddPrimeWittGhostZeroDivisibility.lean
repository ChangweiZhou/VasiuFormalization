import RequestProject.Reuse.OddPrimeWittDefectExponent
import RequestProject.Reuse.WittTeichmullerProductCoefficients

namespace VasiuICM

theorem oddPrime_witt_ghostZero_coeff_dvd (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p)
    (x : WittVector p ℤ) (h0 : (p : ℤ) ∣ x.coeff 0)
    (hg : ∀ n : ℕ, 0 < n → WittVector.ghostComponent n x = 0) :
    ∀ n : ℕ, (p : ℤ)^(n+1) ∣ x.coeff n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      simpa using! h0
    have hs : (p : ℤ)^(2*n+1) ∣
        ∑ i ∈ Finset.range n, (p : ℤ)^i * x.coeff i ^ (p^(n-i)) := by
      apply Finset.dvd_sum
      intro i hi
      have hin : i < n := Finset.mem_range.mp hi
      have hd := pow_dvd_pow_of_dvd (ih i hin) (p^(n-i))
      have hm := mul_dvd_mul (dvd_refl ((p : ℤ)^i)) hd
      rw [← pow_mul, ← pow_add] at hm
      exact dvd_trans (pow_dvd_pow _ (oddPrime_witt_defect_exponent p hp n i hin.le)) hm
    have he := hg n (Nat.pos_of_ne_zero hn)
    simp only [WittVector.ghostComponent_apply, aeval_wittPolynomial,
      Finset.sum_range_succ, Nat.sub_self, pow_zero, pow_one] at he
    have ht : (p : ℤ)^(2*n+1) ∣ (p : ℤ)^n * x.coeff n := by
      have he' : (p : ℤ)^n * x.coeff n =
          -(∑ i ∈ Finset.range n, (p : ℤ)^i * x.coeff i ^ (p^(n-i))) := by
        linear_combination he
      rw [he']
      exact dvd_neg.mpr hs
    have hex : 2*n+1 = n+(n+1) := by omega
    rw [hex, pow_add] at ht
    exact (mul_dvd_mul_iff_left (pow_ne_zero n (by exact_mod_cast (Fact.out : p.Prime).ne_zero))).mp ht

end VasiuICM

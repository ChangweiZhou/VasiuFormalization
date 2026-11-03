import Mathlib.NumberTheory.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (p : ℕ) (σ : A →+* A)

theorem frobeniusGhost_term_dvd
    (hσ : ∀ a : A, (p : A) ∣ σ a - a^p) (n i : ℕ) (hi : i ≤ n) (a : A) :
    (p : A)^(n+1) ∣ (p : A)^i *
      ((σ a)^(p^(n-i)) - a^(p^(n+1-i))) := by
  have h := mul_dvd_mul_left ((p : A)^i) (dvd_sub_pow_of_dvd_sub (hσ a) (n-i))
  have he : i + (n-i+1) = n+1 := by omega
  have hn : n+1-i = n-i+1 := by omega
  have hp : (a^p)^(p^(n-i)) = a^(p^(n+1-i)) := by
    rw [← pow_mul, hn, pow_succ']
  rw [← pow_add, he, hp] at h
  exact h

end VasiuICM

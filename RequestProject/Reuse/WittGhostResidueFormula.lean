import Mathlib.RingTheory.WittVector.Basic

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (A k : Type*) [CommRing A] [CommRing k] [CharP k p]

theorem wittGhost_residue_formula (ρ : A →+* k) (w : WittVector p A) (n : ℕ) :
    ρ (WittVector.ghostComponent n w) = (ρ (w.coeff 0))^(p^n) := by
  simp only [WittVector.ghostComponent_apply, aeval_wittPolynomial,
    map_sum, map_mul, map_pow, map_natCast]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i hi hne
    simp [CharP.cast_eq_zero k p, zero_pow hne]
  · simp

end VasiuICM

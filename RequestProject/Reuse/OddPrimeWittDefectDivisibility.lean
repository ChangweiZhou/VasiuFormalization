import RequestProject.Reuse.OddPrimeWittGhostZeroDivisibility
import RequestProject.Reuse.WittRestrictedShiftFrobenius

namespace VasiuICM

theorem oddPrime_witt_defect_coeff_dvd (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) (n : ℕ) :
    (p : ℤ)^(n+1) ∣
      (WittVector.verschiebung (1 : WittVector p ℤ) - (p : WittVector p ℤ)).coeff n := by
  apply oddPrime_witt_ghostZero_coeff_dvd p hp
  · change (p : ℤ) ∣ WittVector.constantCoeff (p := p) (WittVector.verschiebung (1 : WittVector p ℤ) - (p : WittVector p ℤ))
    rw [map_sub, map_natCast]
    change (p : ℤ) ∣ 0 - (p : ℤ)
    simp
  · intro m hm
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
    simp [WittVector.ghostComponent_verschiebung]

end VasiuICM

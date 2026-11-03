import RequestProject.Reuse.OddPrimeWittDefectDivisibility

namespace VasiuICM

theorem oddPrime_witt_defect_coeff_mem (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p)
    (A : Type*) [CommRing A] (J : Ideal A) (hJ : (p : A) ∈ J) (n : ℕ) :
    (WittVector.verschiebung (1 : WittVector p A) - (p : WittVector p A)).coeff n ∈ J^(n+1) := by
  obtain ⟨b,hb⟩ := oddPrime_witt_defect_coeff_dvd p hp n
  have he := congrArg (Int.castRingHom A) hb
  have hm : WittVector.map (Int.castRingHom A)
      (WittVector.verschiebung (1 : WittVector p ℤ) - (p : WittVector p ℤ)) =
      WittVector.verschiebung (1 : WittVector p A) - (p : WittVector p A) := by
    rw [map_sub, WittVector.map_verschiebung, map_one, map_natCast]
  have hc := congrArg (fun w : WittVector p A => w.coeff n) hm
  simp only [WittVector.map_coeff] at hc
  rw [← hc, he]
  simp only [map_mul, map_pow, map_natCast]
  exact (J^(n+1)).mul_mem_right _ (Ideal.pow_mem_pow hJ (n+1))

theorem oddPrime_witt_defect_restricted (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p)
    (A : Type*) [CommRing A] (J : Ideal A) (hJ : (p : A) ∈ J) :
    wittIdealRestricted p A J
      (WittVector.verschiebung (1 : WittVector p A) - (p : WittVector p A)) := by
  constructor
  · intro n
    exact (Ideal.pow_le_self (by omega : n+1 ≠ 0))
      (oddPrime_witt_defect_coeff_mem p hp A J hJ n)
  · intro N
    refine ⟨N, ?_⟩
    intro n hn
    exact (Ideal.pow_le_pow_right (by omega : N ≤ n+1))
      (oddPrime_witt_defect_coeff_mem p hp A J hJ n)

end VasiuICM

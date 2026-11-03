import RequestProject.Reuse.WittCoordinateAuxiliaryFrame

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "J" => Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → S))

theorem wittCoordinateAuxiliaryKernel_mul_zero (n : ℕ) (hn : 1 ≤ n)
    (x y : Ideal.map (Ideal.Quotient.mk (J^(n+1))) (J^n)) :
    (x : S ⧸ J^(n+1)) * (y : S ⧸ J^(n+1)) = 0 := by
  obtain ⟨f,hf,hfx⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp x.property
  obtain ⟨g,hg,hgy⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp y.property
  rw [← hfx,← hgy,← map_mul]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  have hfg : f*g ∈ J^(n+n) := by
    rw [pow_add]
    exact Ideal.mul_mem_mul hf hg
  exact (Ideal.pow_le_pow_right (by omega : n+1 ≤ n+n)) hfg

theorem wittCoordinateAuxiliaryKernel_frobenius_zero (n : ℕ) (hn : 1 ≤ n)
    (x : Ideal.map (Ideal.Quotient.mk (J^(n+1))) (J^n)) :
    wittCoordinateQuotientFrobenius p k (n+1) (x : S ⧸ J^(n+1)) = 0 := by
  obtain ⟨f,hf,hfx⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp x.property
  rw [← hfx,wittCoordinateQuotientFrobenius_mk]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  have hp : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  exact (Ideal.pow_le_pow_right (by nlinarith : n+1 ≤ p*n))
    (wittCoordinateIdeal_frobenius_mem p k n f hf)

end VasiuICM

import RequestProject.Reuse.WittCoordinateIdealSaturation
import RequestProject.Reuse.WittFullComparisonGhosts

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "J" => Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → S))
local notation "σ" => wittPowerSeriesFrobenius 2 p k

theorem wittCoordinateIdeal_frobenius_le : Ideal.map σ J ≤ J^p := by
  apply Ideal.map_le_iff_le_comap.mpr
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  change σ (MvPowerSeries.X i) ∈ J^p
  rw [wittFinTwoFrobenius_X]
  have hi : MvPowerSeries.X i ∈ J := Ideal.subset_span ⟨i,rfl⟩
  exact Ideal.pow_mem_pow hi p

theorem wittCoordinateIdeal_frobenius_pow_le (n : ℕ) :
    Ideal.map σ (J^n) ≤ J^(p*n) := by
  rw [Ideal.map_pow, pow_mul]
  exact pow_le_pow_left' (wittCoordinateIdeal_frobenius_le p k) n

theorem wittCoordinateIdeal_frobenius_mem (n : ℕ) (f : S) (hf : f ∈ J^n) :
    σ f ∈ J^(p*n) :=
  wittCoordinateIdeal_frobenius_pow_le p k n (Ideal.mem_map_of_mem σ hf)

end VasiuICM

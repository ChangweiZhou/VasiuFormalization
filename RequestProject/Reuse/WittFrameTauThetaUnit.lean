import RequestProject.Reuse.WittFrameTauTheta

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "σ" => wittPowerSeriesFrobenius 2 p k

theorem wittFrameTauTheta_unit_constant :
    IsUnit (1 - (p : WittVector p k)^(p-1)) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  change WittVector.constantCoeff (1 - (p : WittVector p k)^(p-1)) ≠ 0
  have hn : p - 1 ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)
  simp only [map_sub, map_one, map_pow, map_natCast, CharP.cast_eq_zero,
    zero_pow hn, sub_zero, ne_eq, one_ne_zero, not_false_eq_true]

theorem wittFrameTauTheta_exists_unit : ∃ t : S,
    (p : S) * t = σ (σ E) - (σ E)^p ∧
    MvPowerSeries.constantCoeff t = 1 - (p : WittVector p k)^(p-1) ∧ IsUnit t := by
  obtain ⟨t, ht, hc⟩ := wittFrameTauTheta_exists p k
  refine ⟨t, ht, hc, ?_⟩
  apply MvPowerSeries.isUnit_iff_constantCoeff.mpr
  rw [hc]
  exact wittFrameTauTheta_unit_constant p k

end VasiuICM

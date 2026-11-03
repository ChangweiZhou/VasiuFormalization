import RequestProject.Reuse.WittFinTwoDividedFrobenius

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "σ" => wittPowerSeriesFrobenius 2 p k

theorem wittFrameFrobenius_constantCoeff (a : S) :
    MvPowerSeries.constantCoeff (σ a) =
      WittVector.frobenius (MvPowerSeries.constantCoeff a) := by
  change MvPowerSeries.constantCoeff (MvPowerSeries.map WittVector.frobenius
    (MvPowerSeries.expand p (Fact.out : p.Prime).ne_zero a)) = _
  rw [MvPowerSeries.constantCoeff_map, MvPowerSeries.constantCoeff_expand]

theorem wittFrameTheta_constantCoeff :
    MvPowerSeries.constantCoeff (σ E) = (p : WittVector p k) := by
  rw [wittFrameFrobenius_constantCoeff]
  simp only [map_sub, map_natCast, MvPowerSeries.constantCoeff_X, sub_zero]

theorem wittFrameTauTheta_exists : ∃ t : S,
    (p : S) * t = σ (σ E) - (σ E)^p ∧
    MvPowerSeries.constantCoeff t = 1 - (p : WittVector p k)^(p-1) := by
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp (wittFinTwoFrobenius_mod_p p k (σ E))
  refine ⟨t, ht.symm, ?_⟩
  have hc := congrArg (MvPowerSeries.constantCoeff : S →+* WittVector p k) ht
  have hc' : (p : WittVector p k) - (p : WittVector p k)^p =
      (p : WittVector p k) * MvPowerSeries.constantCoeff t := by
    rw [map_sub, map_pow, map_mul, map_natCast,
      wittFrameFrobenius_constantCoeff, wittFrameTheta_constantCoeff, map_natCast] at hc
    exact hc
  apply mul_left_cancel₀ (WittVector.irreducible (k := k) p).ne_zero
  rw [← hc', mul_sub, mul_one]
  congr 1
  have hp : p - 1 + 1 = p := Nat.sub_add_cancel (Fact.out : p.Prime).one_le
  rw [← pow_succ', hp]

end VasiuICM

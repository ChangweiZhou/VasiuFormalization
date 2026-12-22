import RequestProject.Reuse.FinTwoSeriesCurrying

namespace VasiuICM
variable {R : Type*} [CommRing R]

theorem finTwoExponent_eq_iff (n m : ℕ) (d : Fin 2 →₀ ℕ) :
    finTwoExponent n m = d ↔ n = d 0 ∧ m = d 1 := by
  constructor
  · intro h
    exact ⟨by simpa only [finTwoExponent_zero] using! DFunLike.congr_fun h 0,
      by simpa only [finTwoExponent_one] using! DFunLike.congr_fun h 1⟩
  · rintro ⟨rfl,rfl⟩
    exact finTwoExponent_reconstruct d

theorem finTwoSeriesEquiv_C (a : R) :
    finTwoSeriesEquiv (MvPowerSeries.C a) = PowerSeries.C (PowerSeries.C a) := by
  ext n m
  change PowerSeries.coeff m (PowerSeries.coeff n (finTwoSeriesCurry (R := R) (MvPowerSeries.C a))) = _
  rw [finTwoSeriesCurry_coeff]
  by_cases hn : n = 0 <;> by_cases hm : m = 0 <;>
    simp [MvPowerSeries.coeff_C, PowerSeries.coeff_C, finTwoExponent_eq_iff, hn, hm]

theorem finTwoSeriesEquiv_X_zero :
    finTwoSeriesEquiv (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) R) = PowerSeries.X := by
  ext n m
  change PowerSeries.coeff m (PowerSeries.coeff n (finTwoSeriesCurry (R := R) (MvPowerSeries.X (0 : Fin 2)))) = _
  rw [finTwoSeriesCurry_coeff]
  by_cases hn : n = 1 <;> by_cases hm : m = 0 <;>
    simp [MvPowerSeries.X, MvPowerSeries.coeff_monomial, PowerSeries.coeff_X,
      PowerSeries.coeff_one, finTwoExponent_eq_iff, hn, hm]

theorem finTwoSeriesEquiv_X_one :
    finTwoSeriesEquiv (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) R) =
      PowerSeries.C PowerSeries.X := by
  ext n m
  change PowerSeries.coeff m (PowerSeries.coeff n (finTwoSeriesCurry (R := R) (MvPowerSeries.X (1 : Fin 2)))) = _
  rw [finTwoSeriesCurry_coeff]
  by_cases hn : n = 0 <;> by_cases hm : m = 1 <;>
    simp [MvPowerSeries.X, MvPowerSeries.coeff_monomial, PowerSeries.coeff_C,
      PowerSeries.coeff_X, finTwoExponent_eq_iff, hn, hm]

end VasiuICM

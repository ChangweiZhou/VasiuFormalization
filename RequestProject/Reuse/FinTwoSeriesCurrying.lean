import RequestProject.Reuse.FinTwoExponentAntidiagonal

noncomputable section
namespace VasiuICM
variable {R : Type*} [CommRing R]

def finTwoSeriesCurry (f : MvPowerSeries (Fin 2) R) : PowerSeries (PowerSeries R) :=
  PowerSeries.mk (fun n => PowerSeries.mk (fun m => MvPowerSeries.coeff (finTwoExponent n m) f))

def finTwoSeriesUncurry (g : PowerSeries (PowerSeries R)) : MvPowerSeries (Fin 2) R :=
  fun d => PowerSeries.coeff (d 1) (PowerSeries.coeff (d 0) g)

theorem finTwoSeriesCurry_coeff (f : MvPowerSeries (Fin 2) R) (n m : ℕ) :
    PowerSeries.coeff m (PowerSeries.coeff n (finTwoSeriesCurry f)) =
      MvPowerSeries.coeff (finTwoExponent n m) f := by
  simp only [finTwoSeriesCurry, PowerSeries.coeff_mk]

theorem finTwoSeriesUncurry_coeff (g : PowerSeries (PowerSeries R)) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (finTwoSeriesUncurry g) =
      PowerSeries.coeff (d 1) (PowerSeries.coeff (d 0) g) := rfl

theorem finTwoSeriesCurry_uncurry (g : PowerSeries (PowerSeries R)) :
    finTwoSeriesCurry (finTwoSeriesUncurry g) = g := by
  ext n m
  simp only [finTwoSeriesCurry_coeff, finTwoSeriesUncurry_coeff,
    finTwoExponent_zero, finTwoExponent_one]

theorem finTwoSeriesUncurry_curry (f : MvPowerSeries (Fin 2) R) :
    finTwoSeriesUncurry (finTwoSeriesCurry f) = f := by
  ext d
  simp only [finTwoSeriesUncurry_coeff, finTwoSeriesCurry_coeff, finTwoExponent_reconstruct]

theorem finTwoSeriesCurry_mul (f g : MvPowerSeries (Fin 2) R) :
    finTwoSeriesCurry (f * g) = finTwoSeriesCurry f * finTwoSeriesCurry g := by
  ext n m
  rw [finTwoSeriesCurry_coeff, MvPowerSeries.coeff_mul, finTwoExponent_antidiagonal_sum]
  simp only [PowerSeries.coeff_mul, map_sum, finTwoSeriesCurry_coeff]

def finTwoSeriesEquiv : MvPowerSeries (Fin 2) R ≃+* PowerSeries (PowerSeries R) where
  toFun := finTwoSeriesCurry
  invFun := finTwoSeriesUncurry
  left_inv := finTwoSeriesUncurry_curry
  right_inv := finTwoSeriesCurry_uncurry
  map_add' f g := by
    ext n m
    simp only [finTwoSeriesCurry_coeff, map_add]
  map_mul' := finTwoSeriesCurry_mul

end VasiuICM

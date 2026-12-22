import RequestProject.Reuse.PowerSeriesFrobeniusFlat

noncomputable section
namespace VasiuICM
open MvPowerSeries
variable (d : ℕ) (k : Type*) [CommRing k]

/-- Series whose total order is at least the specified cutoff, as an actual ideal. -/
def powerSeriesOrderIdeal (u : ℕ∞) : Ideal (MvPowerSeries (Fin d) k) where
  carrier := {f | u ≤ f.order}
  zero_mem' := by simp
  add_mem' hf hg := (le_min hf hg).trans min_order_le_add
  smul_mem' a f hf := by
    change u ≤ (a * f).order
    exact hf.trans ((le_add_of_nonneg_left (show (0 : ℕ∞) ≤ a.order from zero_le)).trans le_order_mul)

theorem powerSeriesOrderIdeal_mem (u : ℕ∞) (f : MvPowerSeries (Fin d) k) :
    f ∈ powerSeriesOrderIdeal d k u ↔ u ≤ f.order := Iff.rfl

variable (p : ℕ) [ExpChar k p]

theorem powerSeries_frobenius_map_order :
    letI := powerSeries_expChar d p k
    ∀ (I : Ideal (MvPowerSeries (Fin d) k)) (u : ℕ∞),
      (∀ f ∈ I, u ≤ order f) →
      ∀ g ∈ I.map (frobenius (MvPowerSeries (Fin d) k) p), p • u ≤ order g := by
  letI := powerSeries_expChar d p k
  intro I u h g hg
  have hi : I.map (frobenius (MvPowerSeries (Fin d) k) p) ≤ powerSeriesOrderIdeal d k (p • u) := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro f hf
    change p • u ≤ (f ^ p).order
    exact (nsmul_le_nsmul_right (h f hf) p).trans (le_order_pow p)
  exact hi hg
end VasiuICM
#print axioms VasiuICM.powerSeriesOrderIdeal
#print axioms VasiuICM.powerSeriesOrderIdeal_mem
#print axioms VasiuICM.powerSeries_frobenius_map_order

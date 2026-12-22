import RequestProject.Reuse.PowerSeriesOrderIdealPower

noncomputable section
namespace VasiuICM
open MvPowerSeries
variable (σ : Type*) [Fintype σ] (R : Type*) [CommRing R]

def powerSeriesOrderIdeal (n : ℕ) : Ideal (MvPowerSeries σ R) where
  carrier := {f | (n : ℕ∞) ≤ f.order}
  zero_mem' := by simp
  add_mem' hf hg := le_trans (le_min hf hg) min_order_le_add
  smul_mem' a f hf := by
    change (n : ℕ∞) ≤ (a*f).order
    exact le_trans hf (le_trans (le_add_of_nonneg_left (show (0 : ℕ∞) ≤ a.order from zero_le)) le_order_mul)

theorem powerSeries_order_of_mem_variableIdeal_pow (n : ℕ) (f : MvPowerSeries σ R)
    (hf : f ∈ (Ideal.span (Set.range (X : σ → MvPowerSeries σ R)))^n) :
    (n : ℕ∞) ≤ f.order := by
  have hJ : Ideal.span (Set.range (X : σ → MvPowerSeries σ R)) ≤ powerSeriesOrderIdeal σ R 1 := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact one_le_order_iff_constCoeff_eq_zero.mpr (constantCoeff_X i)
  have hpow : ∀ n : ℕ, (Ideal.span (Set.range (X : σ → MvPowerSeries σ R)))^n ≤
      powerSeriesOrderIdeal σ R n := by
    intro n
    induction n with
    | zero => intro g hg; exact (show (0 : ℕ∞) ≤ g.order from zero_le)
    | succ n ih =>
      rw [pow_succ]
      apply Ideal.mul_le.mpr
      intro g hg h hh
      change ((n+1 : ℕ) : ℕ∞) ≤ (g*h).order
      calc ((n+1 : ℕ) : ℕ∞) = (n : ℕ∞)+1 := by simp
           _ ≤ g.order+h.order := add_le_add (ih hg) (hJ hh)
           _ ≤ (g*h).order := le_order_mul
  exact hpow n hf

theorem powerSeries_mem_variableIdeal_pow_iff_order (n : ℕ) (f : MvPowerSeries σ R) :
    f ∈ (Ideal.span (Set.range (X : σ → MvPowerSeries σ R)))^n ↔ (n : ℕ∞) ≤ f.order :=
  ⟨powerSeries_order_of_mem_variableIdeal_pow σ R n f,
    powerSeries_mem_variableIdeal_pow_of_order σ R n f⟩

end VasiuICM

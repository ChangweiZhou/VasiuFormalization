import Mathlib.RingTheory.MvPowerSeries.Order

noncomputable section
namespace VasiuICM
open MvPowerSeries
variable (σ : Type*) [Fintype σ] (R : Type*) [CommRing R]

/-- A nonzero exponent has a positive coordinate. -/
theorem exponent_exists_positive (e : σ →₀ ℕ) (he : e ≠ 0) : ∃ i, e i ≠ 0 := by
  by_contra! h
  apply he
  ext i
  exact h i

/-- Partition a series among a selected positive coordinate of each nonconstant monomial. -/
def powerSeriesCoordinatePart (i : σ) (f : MvPowerSeries σ R) : MvPowerSeries σ R := by
  classical
  exact fun e => if he : e = 0 then 0 else
    if Classical.choose (exponent_exists_positive σ e he) = i then coeff e f else 0

theorem powerSeriesCoordinatePart_dvd (i : σ) (f : MvPowerSeries σ R) :
    X i ∣ powerSeriesCoordinatePart σ R i f := by
  classical
  apply X_dvd_iff.mpr
  intro e hei
  change (if he : e = 0 then 0 else
    if Classical.choose (exponent_exists_positive σ e he) = i then coeff e f else 0) = 0
  split_ifs with he hi
  · rfl
  · have hp := Classical.choose_spec (exponent_exists_positive σ e he)
    exact False.elim (hp (hi ▸ hei))
  · rfl

theorem powerSeriesCoordinatePart_sum (f : MvPowerSeries σ R)
    (hf : constantCoeff f = 0) :
    ∑ i, powerSeriesCoordinatePart σ R i f = f := by
  classical
  ext e
  rw [map_sum]
  by_cases he : e = 0
  · subst e
    change (∑ i : σ, (if h : (0 : σ →₀ ℕ) = 0 then 0 else
      if Classical.choose (exponent_exists_positive σ 0 h) = i then coeff 0 f else 0)) = coeff 0 f
    simp only [dite_true, Finset.sum_const_zero]
    exact hf.symm
  · change (∑ i : σ, (if h : e = 0 then 0 else
      if Classical.choose (exponent_exists_positive σ e h) = i then coeff e f else 0)) = coeff e f
    simp only [dif_neg he]
    simp

/-- Divide a zero-constant series by its coordinate ideal, preserving the order bound. -/
theorem powerSeries_coordinate_division (f : MvPowerSeries σ R)
    (hf : constantCoeff f = 0) (n : ℕ) (hn : ((n + 1 : ℕ) : ℕ∞) ≤ f.order) :
    ∃ g : σ → MvPowerSeries σ R,
      f = ∑ i, X i * g i ∧ ∀ i, (n : ℕ∞) ≤ (g i).order := by
  classical
  choose g hg using (fun i => powerSeriesCoordinatePart_dvd σ R i f)
  refine ⟨g, ?_, ?_⟩
  · rw [← powerSeriesCoordinatePart_sum σ R f hf]
    exact Finset.sum_congr rfl (fun i _ => hg i)
  · intro i
    apply nat_le_order
    intro e he
    have hc : coeff (Finsupp.single i 1 + e) f = 0 := by
      apply coeff_of_lt_order
      apply lt_of_lt_of_le _ hn
      apply ENat.coe_lt_coe.mpr
      simp only [map_add, Finsupp.degree_single]
      omega
    have hp : coeff (Finsupp.single i 1 + e) (powerSeriesCoordinatePart σ R i f) = 0 := by
      change (if h : Finsupp.single i 1 + e = 0 then 0 else
        if Classical.choose (exponent_exists_positive σ (Finsupp.single i 1 + e) h) = i
        then coeff (Finsupp.single i 1 + e) f else 0) = 0
      simp only [hc, ite_self, dite_eq_ite, ite_self]
    rw [hg i] at hp
    simpa only [X, coeff_add_monomial_mul, one_mul] using! hp
end VasiuICM
#print axioms VasiuICM.powerSeries_coordinate_division

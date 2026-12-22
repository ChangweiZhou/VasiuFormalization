import RequestProject.Reuse.PowerSeriesNormalizedReductionSplit
import RequestProject.Reuse.PowerSeriesOrderIdealPower
import Mathlib.RingTheory.MvPowerSeries.Inverse

noncomputable section
namespace VasiuICM
open MvPowerSeries
variable (σ : Type*) [Fintype σ] (R K A : Type*) [CommRing R] [CommRing K] [CommRing A]

/-- A normalized power-series presentation converts nonmembership in an ideal power to a strict reduced-order bound. No presentation existence is assumed implicitly. -/
theorem normalizedPresentation_reducedOrder_lt
    (f : R →+* K) (r : R) (hker : RingHom.ker f = Ideal.span {r})
    (h : MvPowerSeries σ R) (hzero : constantCoeff h = 0)
    (q : MvPowerSeries σ R →+* A) (hq : q (C r - h) = 0)
    (m : Ideal A) (hX : ∀ i, q (X i) ∈ m) (n : ℕ)
    (hn : q (C r) ∉ m ^ n) :
    (MvPowerSeries.map f h).order < (n : ℕ∞) := by
  by_contra! horder
  obtain ⟨b, g, hb, hd, hg⟩ :=
    powerSeries_normalized_reduction_split σ R K f r hker h hzero n horder
  have hgm := powerSeries_mem_variableIdeal_pow_of_order σ R n g hg
  have hmap : Ideal.map q (Ideal.span (Set.range (X : σ → MvPowerSeries σ R))) ≤ m := by
    apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hX i
  have hqg : q g ∈ m ^ n := by
    apply (pow_le_pow_left' hmap n)
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem q hgm
  have hu : IsUnit (1 - b) := by
    apply isUnit_iff_constantCoeff.mpr
    simpa only [map_sub, map_one, hb, sub_zero] using! (isUnit_one : IsUnit (1 : R))
  have hrel : q (C r) = q h := by
    exact sub_eq_zero.mp (by simpa only [map_sub] using! hq)
  have hdq := congrArg q hd
  simp only [map_add, map_mul] at hdq
  have hmul : q (C r) * q (1 - b) = q g := by
    rw [map_sub, map_one]
    calc
      q (C r) * (1 - q b) = q (C r) - q (C r) * q b := by ring
      _ = q g := sub_eq_iff_eq_add.mpr (hrel.trans (hdq.trans (add_comm _ _)))
  apply hn
  apply (m ^ n).mul_unit_mem_iff_mem (hu.map q) |>.mp
  rw [hmul]
  exact hqg
end VasiuICM
#print axioms VasiuICM.normalizedPresentation_reducedOrder_lt

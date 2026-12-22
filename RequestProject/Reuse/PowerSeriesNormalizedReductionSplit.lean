import RequestProject.Reuse.PowerSeriesPrincipalReduction
import Mathlib.RingTheory.MvPowerSeries.Order

noncomputable section
namespace VasiuICM
open MvPowerSeries
variable (σ : Type*) (R K : Type*) [CommRing R] [CommRing K]

/-- Low-degree coefficient division, normalized to preserve zero constant term. -/
theorem powerSeries_normalized_reduction_split
    (f : R →+* K) (r : R) (hker : RingHom.ker f = Ideal.span {r})
    (h : MvPowerSeries σ R) (hzero : constantCoeff h = 0) (n : ℕ)
    (horder : (n : ℕ∞) ≤ (MvPowerSeries.map f h).order) :
    ∃ b g : MvPowerSeries σ R,
      constantCoeff b = 0 ∧ h = C r * b + g ∧ (n : ℕ∞) ≤ g.order := by
  classical
  have hd (e : σ →₀ ℕ) (he : e.degree < n) : r ∣ coeff e h := by
    apply Ideal.mem_span_singleton.mp
    rw [← hker]
    change f (coeff e h) = 0
    have hc := coeff_of_lt_order (f := MvPowerSeries.map f h)
      (lt_of_lt_of_le (ENat.coe_lt_coe.mpr he) horder)
    simpa only [coeff_map] using! hc
  let b : MvPowerSeries σ R := fun e =>
    if he0 : e = 0 then 0 else
      if he : e.degree < n then Classical.choose (hd e he) else 0
  refine ⟨b, h - C r * b, ?_, ?_, ?_⟩
  · change b 0 = 0
    simp only [b, dif_pos rfl]
  · ring
  · apply nat_le_order
    intro e he
    simp only [map_sub, coeff_C_mul]
    by_cases he0 : e = 0
    · subst e
      have hz : coeff 0 h = 0 := hzero
      have hb0 : coeff (0 : σ →₀ ℕ) b = 0 := by
        change b 0 = 0
        simp only [b, dif_pos rfl]
      rw [hz, hb0, mul_zero, sub_self]
    · have hb : coeff e b = Classical.choose (hd e he) := by
        change b e = _
        simp only [b, dif_neg he0, dif_pos he]
      rw [hb, ← Classical.choose_spec (hd e he), sub_self]
end VasiuICM
#print axioms VasiuICM.powerSeries_normalized_reduction_split

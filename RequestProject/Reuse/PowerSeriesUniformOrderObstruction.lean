import RequestProject.Reuse.PowerSeriesUniformAnnihilator
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

noncomputable section
namespace VasiuICM
open MvPowerSeries
variable (d : ℕ) (k : Type*) [Field k]
variable (M N : Type*) [AddCommGroup M] [AddCommGroup N]
  [Module (MvPowerSeries (Fin d) k) M] [Module (MvPowerSeries (Fin d) k) N]

/-- The strict order contradiction in the characteristic-p argument.
The image hypothesis is literal annihilation of the cokernel, not injectivity of the map. -/
theorem powerSeries_uniformOrder_image_obstruction
    (p u : ℕ) (hu : 0 < u) (h : MvPowerSeries (Fin d) k)
    (he : h.order < ((p - 1 : ℕ) : ℕ∞))
    (hbound : ∀ c : M, ∃ g : MvPowerSeries (Fin d) k,
      g.order ≤ (u : ℕ∞) ∧ g • c = 0)
    (φ : M →ₗ[MvPowerSeries (Fin d) k] N)
    (himage : ∀ z : N, h • z ∈ LinearMap.range φ)
    (z : N) (hz : ∀ g : MvPowerSeries (Fin d) k,
      g • z = 0 → p • (u : ℕ∞) ≤ g.order) : False := by
  obtain ⟨c, hc⟩ := himage z
  obtain ⟨g, hg, hgc⟩ := hbound c
  have hprod : (g * h) • z = 0 := by
    rw [mul_smul, ← hc, ← map_smul, hgc, map_zero]
  have hi := hz (g * h) hprod
  rw [order_mul] at hi
  have hefin : h.order ≠ ⊤ := ne_top_of_lt he
  have heq : (h.order.toNat : ℕ∞) = h.order := ENat.coe_toNat hefin
  have hi' : p * u ≤ u + h.order.toNat := by
    have hi'' : p • (u : ℕ∞) ≤ (u : ℕ∞) + h.order := hi.trans (add_le_add hg le_rfl)
    rw [← heq] at hi''
    simpa only [nsmul_eq_mul, ← Nat.cast_mul, ← Nat.cast_add, ENat.coe_le_coe] using! hi''
  have he' : h.order.toNat < p - 1 := by
    rw [← heq] at he
    exact ENat.coe_lt_coe.mp he
  have hp : 1 ≤ p := by omega
  have hm : p - 1 ≤ (p - 1) * u := Nat.le_mul_of_pos_right _ hu
  have hsplit : p * u = u + (p - 1) * u := by
    conv_lhs => rw [← Nat.sub_add_cancel hp]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
  omega
end VasiuICM
#print axioms VasiuICM.powerSeries_uniformOrder_image_obstruction

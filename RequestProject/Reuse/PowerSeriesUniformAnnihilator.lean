import RequestProject.Reuse.PowerSeriesFrobeniusOrderIdeal
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.Data.Nat.Find

noncomputable section
namespace VasiuICM
open MvPowerSeries
variable (d : ℕ) (k : Type*) [Field k]
variable (M : Type*) [AddCommGroup M] [Module (MvPowerSeries (Fin d) k) M] [Nontrivial M]

/-- A single nonzero annihilator gives the minimal positive uniform order bound
and an element attaining its lower bound. No finite-generation assumption is used. -/
theorem powerSeries_uniformAnnihilator_witness
    (a : MvPowerSeries (Fin d) k) (ha : a ≠ 0) (hkill : ∀ c : M, a • c = 0) :
    ∃ u : ℕ, 0 < u ∧
      (∀ c : M, ∃ g : MvPowerSeries (Fin d) k, g.order ≤ (u : ℕ∞) ∧ g • c = 0) ∧
      ∃ c : M, ∀ g : MvPowerSeries (Fin d) k, g • c = 0 → (u : ℕ∞) ≤ g.order := by
  classical
  let P : ℕ → Prop := fun n => ∀ c : M, ∃ g : MvPowerSeries (Fin d) k,
    g.order ≤ (n : ℕ∞) ∧ g • c = 0
  have hex : ∃ n, P n := by
    refine ⟨a.order.toNat, fun c => ⟨a, ?_, hkill c⟩⟩
    exact le_of_eq (ne_zero_iff_order_finite.mp ha).symm
  let u := Nat.find hex
  have hu : P u := Nat.find_spec hex
  have hu0 : 0 < u := by
    by_contra hn
    have hz : u = 0 := Nat.eq_zero_of_not_pos hn
    obtain ⟨c, hc⟩ := exists_ne (0 : M)
    obtain ⟨g, hg, hgc⟩ := hu c
    have hgo : g.order = 0 := le_antisymm (by simpa [hz] using! hg) (zero_le _)
    have hconst : g.constantCoeff ≠ 0 := by
      intro h
      exact (order_ne_zero_iff_constCoeff_eq_zero.mpr h) hgo
    have hunit : IsUnit g := isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hconst)
    exact hc (hunit.smul_eq_zero.mp hgc)
  refine ⟨u, hu0, hu, ?_⟩
  obtain ⟨v, hv⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hu0)
  have hnot : ¬ P v := Nat.find_min hex (by dsimp [u] at hv ⊢; omega)
  simp only [P, not_forall, not_exists, not_and] at hnot
  obtain ⟨c, hc⟩ := hnot
  refine ⟨c, fun g hg => ?_⟩
  have hlt : (v : ℕ∞) < g.order := lt_of_not_ge (fun h => hc g h hg)
  rw [hv, Nat.cast_succ]
  exact (ENat.add_one_le_iff (ENat.coe_ne_top v)).mpr hlt
end VasiuICM
#print axioms VasiuICM.powerSeries_uniformAnnihilator_witness

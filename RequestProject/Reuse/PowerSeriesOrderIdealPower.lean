import RequestProject.Reuse.PowerSeriesCoordinateDivision
import Mathlib.RingTheory.Ideal.Operations

noncomputable section
namespace VasiuICM
open MvPowerSeries
variable (σ : Type*) [Fintype σ] (R : Type*) [CommRing R]

/-- High total order gives membership in the literal power of the coordinate ideal. -/
theorem powerSeries_mem_variableIdeal_pow_of_order
    (n : ℕ) (f : MvPowerSeries σ R) (hf : (n : ℕ∞) ≤ f.order) :
    f ∈ (Ideal.span (Set.range (X : σ → MvPowerSeries σ R))) ^ n := by
  classical
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have hzero : constantCoeff f = 0 := by
      apply one_le_order_iff_constCoeff_eq_zero.mp
      exact le_trans (by exact_mod_cast Nat.succ_pos n) hf
    obtain ⟨g, hg, hgo⟩ := powerSeries_coordinate_division σ R f hzero n hf
    rw [hg, pow_succ']
    apply Submodule.sum_mem
    intro i hi
    exact Ideal.mul_mem_mul (Ideal.subset_span ⟨i, rfl⟩) (ih (g i) (hgo i))
end VasiuICM
#print axioms VasiuICM.powerSeries_mem_variableIdeal_pow_of_order

import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.PadicIntegers

/-! Genuine local congruence neighborhoods in the native p-adic integer ring.
The bound is uniform over every integral multiplier, as needed by principal
adelic congruence cofinality. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Filter
open scoped Topology
namespace VasiuICM

theorem padicInt_exists_power_mul_subset {p : ℕ} [Fact p.Prime]
    (U : Set (PadicInt p)) (hU : U ∈ 𝓝 (0 : PadicInt p)) :
    ∃ k : ℕ, ∀ x : PadicInt p, (p : PadicInt p)^k * x ∈ U := by
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨k,hk⟩ := PadicInt.exists_pow_neg_lt (p := p) hε
  refine ⟨k,fun x => hball ?_⟩
  rw [Metric.mem_ball,dist_zero_right]
  calc
    ‖(p : PadicInt p)^k * x‖ = ‖(p : PadicInt p)^k‖ * ‖x‖ := norm_mul _ _
    _ ≤ ‖(p : PadicInt p)^k‖ * 1 :=
      mul_le_mul_of_nonneg_left (PadicInt.norm_le_one x) (norm_nonneg _)
    _ = (p : ℝ)^(-(k : ℤ)) := by rw [mul_one,PadicInt.norm_p_pow]
    _ < ε := hk

end VasiuICM
#print axioms VasiuICM.padicInt_exists_power_mul_subset

import RequestProject.Reuse.NYLLPowerSeriesComplete
import Mathlib.RingTheory.PowerSeries.Basic

namespace VasiuICM
open IsLocalRing PowerSeries
variable (A : Type*) [CommRing A] [IsLocalRing A]
variable (r : A) (hr : maximalIdeal A = Ideal.span {r})

include hr in
theorem powerSeries_maximalIdeal_span_pair :
    maximalIdeal (PowerSeries A) = Ideal.span {PowerSeries.C r, PowerSeries.X} := by
  have hc : maximalIdeal (PowerSeries A) =
      (maximalIdeal A).comap (PowerSeries.constantCoeff (R := A)) :=
    AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.MvPowerSeries_isAdicComplete_maximalIdeal.M4cP4PS.maximalIdeal_eq_comap
  apply le_antisymm
  · intro f hf
    have hf0 : constantCoeff f ∈ maximalIdeal A := by
      rw [hc] at hf
      exact hf
    rw [hr, Ideal.mem_span_singleton] at hf0
    obtain ⟨a, ha⟩ := hf0
    rw [eq_X_mul_shift_add_const f, ha, map_mul]
    apply Ideal.add_mem
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))
  · apply Ideal.span_le.mpr
    intro f hf
    rcases Set.mem_insert_iff.mp hf with rfl | hf
    · rw [hc]
      change constantCoeff (C r) ∈ maximalIdeal A
      rw [constantCoeff_C, hr]
      exact Ideal.mem_span_singleton_self r
    · rcases Set.mem_singleton_iff.mp hf with rfl
      rw [hc]
      change constantCoeff (X : PowerSeries A) ∈ maximalIdeal A
      rw [constantCoeff_X]
      exact Ideal.zero_mem _

end VasiuICM

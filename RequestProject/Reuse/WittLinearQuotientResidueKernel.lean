import RequestProject.Reuse.WittKappaAugmentationDecomposition
import RequestProject.Reuse.WittFullComparisonGhosts

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "S" => MvPowerSeries (Fin 2) W
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}
local notation "π" => Ideal.Quotient.mk (Ideal.span {E})
local notation "J" => Ideal.span ({(p : Q), π (MvPowerSeries.X (1 : Fin 2))} : Set Q)

theorem wittLinearQuotientResidue_kernel :
    RingHom.ker (wittLinearQuotientResidue p k) = J := by
  apply le_antisymm
  · intro q hq
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hc : WittVector.constantCoeff (MvPowerSeries.constantCoeff a) = 0 := hq
    have hm : MvPowerSeries.constantCoeff a ∈ Ideal.span {(p : W)} := by
      rw [← WittVector.ker_constantCoeff]
      exact hc
    obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp hm
    let f : S := a - MvPowerSeries.C (MvPowerSeries.constantCoeff a)
    have hf : MvPowerSeries.constantCoeff f = 0 := by simp [f]
    obtain ⟨g₀,h₀⟩ := powerSeriesCoordinatePart_dvd (Fin 2) W 0 f
    obtain ⟨g₁,h₁⟩ := powerSeriesCoordinatePart_dvd (Fin 2) W 1 f
    have hd := powerSeriesCoordinatePart_sum (Fin 2) W f hf
    rw [Fin.sum_univ_two, h₀, h₁] at hd
    have ha : a = MvPowerSeries.C (MvPowerSeries.constantCoeff a) +
        (MvPowerSeries.X 0 * g₀ + MvPowerSeries.X 1 * g₁) := by
      rw [hd]; dsimp [f]; ring
    rw [ha, map_add, map_add, hb, map_mul, map_natCast, map_mul, map_mul,
      wittFinTwoQuotient_X_zero]
    simp only [map_mul, map_natCast]
    apply Ideal.add_mem
    · apply Ideal.mul_mem_right
      exact Ideal.subset_span (Set.mem_insert _ _)
    · apply Ideal.add_mem
      · apply Ideal.mul_mem_right
        exact Ideal.subset_span (Set.mem_insert _ _)
      · apply Ideal.mul_mem_right
        exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  · apply Ideal.span_le.mpr
    intro a ha
    rcases ha with rfl | ha
    · change wittLinearQuotientResidue p k (p : Q) = 0
      simp
    · rcases Set.mem_singleton_iff.mp ha with rfl
      change wittLinearQuotientResidue p k (π (MvPowerSeries.X (1 : Fin 2))) = 0
      rw [wittLinearQuotientResidue_mk]
      simp

end VasiuICM

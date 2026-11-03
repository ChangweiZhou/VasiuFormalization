import RequestProject.Reuse.WittKappaAugmentationDecomposition
import RequestProject.Reuse.WittAdditionWeightedIdeal
import RequestProject.Reuse.WittTeichmullerProductCoefficients
import RequestProject.Reuse.WittLinearQuotientPrimeRegular

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "S" => MvPowerSeries (Fin 2) W
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}
local notation "π" => Ideal.Quotient.mk (Ideal.span {E})
local notation "J" => Ideal.span ({(p : Q), π (MvPowerSeries.X (1 : Fin 2))} : Set Q)

theorem wittKappa_augmentation_coeff_mem_pow (a : S) (n : ℕ) :
    (wittFinTwoFullWittKappa p k a -
      wittFullCoefficientSection p k (MvPowerSeries.constantCoeff a)).coeff n ∈ J^(p^n) := by
  obtain ⟨g₀,g₁,hg⟩ := wittKappa_augmentation_decomposition p k a
  rw [hg]
  apply wittAddition_coeff_mem_weighted_ideal p Q J
  · intro i
    rw [wittTeichmuller_mul_coeff p Q (wittLinearQuotient_prime_regular p k)]
    apply Ideal.mul_mem_right
    exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_insert _ _)) (p^i)
  · intro i
    rw [wittTeichmuller_mul_coeff p Q (wittLinearQuotient_prime_regular p k)]
    apply Ideal.mul_mem_right
    exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))) (p^i)

end VasiuICM

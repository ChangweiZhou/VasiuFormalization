import RequestProject.Reuse.WittKappaAugmentationDecay

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "S" => MvPowerSeries (Fin 2) W
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}
local notation "π" => Ideal.Quotient.mk (Ideal.span {E})
local notation "J" => Ideal.span ({(p : Q), π (MvPowerSeries.X (1 : Fin 2))} : Set Q)

theorem wittKappa_augmentation_tail (a : S) (N : ℕ) :
    ∀ n ≥ N, (wittFinTwoFullWittKappa p k a -
      wittFullCoefficientSection p k (MvPowerSeries.constantCoeff a)).coeff n ∈ J^N := by
  intro n hn
  have hnp : n ≤ p^n := (n.lt_pow_self (Fact.out : p.Prime).one_lt).le
  exact Ideal.pow_le_pow_right (hn.trans hnp) (wittKappa_augmentation_coeff_mem_pow p k a n)

theorem wittKappa_augmentation_coordinate_decay (a : S) :
    ∀ N : ℕ, ∃ M : ℕ, ∀ n ≥ M, (wittFinTwoFullWittKappa p k a -
      wittFullCoefficientSection p k (MvPowerSeries.constantCoeff a)).coeff n ∈ J^N :=
  fun N => ⟨N, wittKappa_augmentation_tail p k a N⟩

end VasiuICM

import RequestProject.Reuse.WittLinearQuotientResidueMaximal
import RequestProject.Reuse.WittKappaAugmentationTail

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "S" => MvPowerSeries (Fin 2) W
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}
local notation "π" => Ideal.Quotient.mk (Ideal.span {E})
local notation "J" => Ideal.span ({(p : Q), π (MvPowerSeries.X (1 : Fin 2))} : Set Q)

theorem wittLinearQuotient_isLocalRing : IsLocalRing Q := by
  letI : Nontrivial Q := (wittLinearQuotientResidue p k).domain_nontrivial
  exact IsLocalRing.of_surjective' π Ideal.Quotient.mk_surjective

local instance quotientLocal : IsLocalRing Q := wittLinearQuotient_isLocalRing p k

theorem wittLinearQuotient_maximalIdeal : IsLocalRing.maximalIdeal Q = J :=
  (IsLocalRing.eq_maximalIdeal (wittLinearQuotientResidue_ideal_isMaximal p k)).symm

theorem wittKappa_augmentation_maximalIdeal_decay (a : S) :
    ∀ N : ℕ, ∃ M : ℕ, ∀ n ≥ M, (wittFinTwoFullWittKappa p k a -
      wittFullCoefficientSection p k (MvPowerSeries.constantCoeff a)).coeff n ∈
        (IsLocalRing.maximalIdeal Q)^N := by
  rw [wittLinearQuotient_maximalIdeal]
  exact wittKappa_augmentation_coordinate_decay p k a

end VasiuICM

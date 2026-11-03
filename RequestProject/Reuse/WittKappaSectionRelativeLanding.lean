import RequestProject.Reuse.WittSectionRestrictedCarrier
import RequestProject.Reuse.WittLinearQuotientLocalIdeal
import RequestProject.Reuse.WittFullCoefficientFrobenius

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "S" => MvPowerSeries (Fin 2) W
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}

theorem wittKappa_augmentation_restricted (a : S) :
    wittIdealRestricted p Q (RingHom.ker (wittLinearQuotientResidue p k))
      (wittFinTwoFullWittKappa p k a -
        wittFullCoefficientSection p k (MvPowerSeries.constantCoeff a)) := by
  constructor
  · exact wittKappa_augmentation_coeff_mem p k a
  · rw [wittLinearQuotientResidue_kernel]
    exact wittKappa_augmentation_coordinate_decay p k a

theorem wittKappa_sectionRelative_mem (a : S) :
    wittFinTwoFullWittKappa p k a ∈
      wittSectionRestrictedCarrier p Q k (wittLinearQuotientResidue p k)
        (wittFullCoefficientSection p k) :=
  ⟨MvPowerSeries.constantCoeff a, wittKappa_augmentation_restricted p k a⟩

theorem wittKappa_sectionRelative_unique (a : S) :
    ∃! b : W, wittIdealRestricted p Q (RingHom.ker (wittLinearQuotientResidue p k))
      (wittFinTwoFullWittKappa p k a - wittFullCoefficientSection p k b) := by
  refine ⟨MvPowerSeries.constantCoeff a, wittKappa_augmentation_restricted p k a, ?_⟩
  intro b hb
  exact wittSectionRestricted_witness_unique p Q k (wittLinearQuotientResidue p k)
    (wittFullCoefficientSection p k) (wittFullCoefficientSection_splitting p k)
    (wittFinTwoFullWittKappa p k a) b (MvPowerSeries.constantCoeff a) hb
    (wittKappa_augmentation_restricted p k a)

end VasiuICM

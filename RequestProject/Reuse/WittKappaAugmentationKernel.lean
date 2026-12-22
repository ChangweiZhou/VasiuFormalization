import RequestProject.Reuse.WittKappaResidueReadback

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "S" => MvPowerSeries (Fin 2) W
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}

theorem wittKappa_augmentation_coeff_mem (a : S) (n : ℕ) :
    (wittFinTwoFullWittKappa p k a -
      wittFullCoefficientSection p k (MvPowerSeries.constantCoeff a)).coeff n ∈
        RingHom.ker (wittLinearQuotientResidue p k) := by
  have hs := RingHom.congr_fun (wittFullCoefficientSection_splitting p k)
    (MvPowerSeries.constantCoeff a)
  have hz : WittVector.map (wittLinearQuotientResidue p k)
      (wittFinTwoFullWittKappa p k a -
        wittFullCoefficientSection p k (MvPowerSeries.constantCoeff a)) = 0 := by
    rw [map_sub, wittKappa_residue_readback]
    change MvPowerSeries.constantCoeff a - _ = 0
    exact sub_eq_zero.mpr hs.symm
  have hc := congrArg (fun w : W => w.coeff n) hz
  change wittLinearQuotientResidue p k _ = 0
  simpa only [WittVector.map_coeff, WittVector.zero_coeff] using! hc

end VasiuICM

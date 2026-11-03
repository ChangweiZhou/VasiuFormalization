import RequestProject.Reuse.WittFullCoefficientSection
import RequestProject.Reuse.WittFrameTauTheta

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "S" => MvPowerSeries (Fin 2) W
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}

theorem wittKappa_residue_readback (a : S) :
    WittVector.map (wittLinearQuotientResidue p k) (wittFinTwoFullWittKappa p k a) =
      MvPowerSeries.constantCoeff a := by
  have hn := wittFrobeniusLiftHom_naturality p S W (wittPowerSeriesFrobenius 2 p k)
    WittVector.frobenius (wittFinTwo_prime_regular p k) (wittCoefficient_prime_regular p k)
    (wittFinTwo_frobenius_dvd p k) (wittCoefficient_frobenius_dvd p k)
    MvPowerSeries.constantCoeff (wittFrameFrobenius_constantCoeff p k) a
  have hs := RingHom.congr_fun (wittCoefficientCanonicalDelta_splitting p k)
    (MvPowerSeries.constantCoeff a)
  apply WittVector.ext
  intro n
  have hc := congrArg (fun w : WittVector p W => WittVector.constantCoeff (w.coeff n)) hn
  have hd := congrArg (fun w : W => w.coeff n) hs
  change WittVector.constantCoeff ((wittCoefficientCanonicalDelta p k (MvPowerSeries.constantCoeff a)).coeff n) = _ at hd
  change WittVector.constantCoeff (MvPowerSeries.constantCoeff
    ((wittFinTwoCanonicalDelta p k a).coeff n)) = _ at hc
  change wittLinearQuotientResidue p k
    (Ideal.Quotient.mk (Ideal.span {E}) ((wittFinTwoCanonicalDelta p k a).coeff n)) = _
  rw [wittLinearQuotientResidue_mk]
  exact hc.trans hd

theorem wittFullCoefficientSection_injective : Function.Injective (wittFullCoefficientSection p k) := by
  intro a b h
  have he := congrArg (WittVector.map (wittLinearQuotientResidue p k)) h
  have ha := RingHom.congr_fun (wittFullCoefficientSection_splitting p k) a
  have hb := RingHom.congr_fun (wittFullCoefficientSection_splitting p k) b
  exact ha.symm.trans (he.trans hb)

end VasiuICM

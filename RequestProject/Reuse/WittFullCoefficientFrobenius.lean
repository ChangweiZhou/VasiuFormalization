import RequestProject.Reuse.WittFullCoefficientSection

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "S" => MvPowerSeries (Fin 2) W
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}

theorem wittFullCoefficientSection_frobenius (a : W) :
    WittVector.frobenius (wittFullCoefficientSection p k a) =
      wittFullCoefficientSection p k (WittVector.frobenius a) := by
  change WittVector.frobenius (wittFinTwoFullWittKappa p k (MvPowerSeries.C a)) = _
  rw [wittFinTwoFullWittKappa_frobenius, wittFinTwoFrobenius_C]
  rfl

end VasiuICM

import RequestProject.Reuse.WittKernelDividedFrobenius
import RequestProject.Reuse.WittFullComparisonMultiplierUnit

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}
local notation "σ" => wittPowerSeriesFrobenius 2 p k
local notation "J" => RingHom.ker (WittVector.constantCoeff : WittVector p Q →+* Q)

def wittFullKappaIdealElement (z : Ideal.span {E}) : J :=
  ⟨wittFinTwoFullWittKappa p k z, wittFinTwoFullWittKappa_ideal p k z z.property⟩

theorem wittFullKappa_divided_compatibility (z : Ideal.span {E}) :
    wittKernelDividedFrobenius p Q (wittFullKappaIdealElement p k z) =
      wittFullComparisonMultiplier p k *
        wittFinTwoFullWittKappa p k (wittFinTwoDividedFrobenius p k z) := by
  letI : IsDomain S := wittFinTwo_isDomain p k
  let b := (principalIdealCoordinateEquiv S E (wittFinTwoRelation_ne_zero p k)).symm z
  have hb : b * E = (z : S) :=
    principalIdealCoordinateEquiv_symm_mul S E (wittFinTwoRelation_ne_zero p k) z
  have hd : wittFinTwoDividedFrobenius p k z = σ b := rfl
  apply WittVector.verschiebung_injective
  rw [wittKernelDividedFrobenius_verschiebung, hd,
    ← wittFinTwoFullWittKappa_frobenius, WittVector.verschiebung_mul_frobenius,
    wittFullComparisonMultiplier_verschiebung, ← map_mul]
  change wittFinTwoFullWittKappa p k (z : S) = wittFinTwoFullWittKappa p k (E*b)
  congr 1
  exact hb.symm.trans (mul_comm b E)

end VasiuICM

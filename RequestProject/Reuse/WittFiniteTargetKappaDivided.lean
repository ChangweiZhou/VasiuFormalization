import RequestProject.Reuse.WittFullToFiniteDivided
import RequestProject.Reuse.WittCoordinateQuotientIdealSurjective
import RequestProject.Reuse.WittFiniteTargetKappaIdeal
import RequestProject.Reuse.WittFiniteTargetComparisonMultiplier
import RequestProject.Reuse.WittRestrictedKappaDividedCompatibility

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p:S) - MvPowerSeries.X (0:Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}
local notation "J" => Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → S))
local instance finiteKappaDividedLocal : IsLocalRing Q := wittLinearQuotient_isLocalRing p k
local notation "m" => IsLocalRing.maximalIdeal Q
variable (n : ℕ) (hn : 1≤n)
local notation "Bn" => wittFiniteTargetRestrictedSubring p k n hn
local notation "In" => RingHom.ker (wittFiniteTargetConstantCoeff p k n hn)
local notation "Bfull" => wittFinTwoRestrictedSubring p k
local notation "Ifull" => RingHom.ker (wittRestrictedConstantCoeff p k)
local notation "Sn" => S ⧸ J^n
local notation "Hn" => Ideal.span {Ideal.Quotient.mk (J^n) E}
variable (hp : 3≤p)

theorem wittFiniteTargetKappaIdealMap_projection (z : Ideal.span {E}) :
    wittFullToFiniteKernelMap p k n hn (wittRestrictedKappaIdealElement p k z) =
      wittFiniteTargetKappaIdealMap p k n hn (wittCoordinateQuotientIdealElement p k n z) := by
  apply Subtype.ext
  have he := congrArg (wittFiniteTargetKappaQuotient p k n hn)
    (wittCoordinateQuotientIdealElement_coe p k n z)
  exact he.symm

theorem wittFiniteTargetKappa_divided_compatibility
    (z : Hn) :
    wittFiniteTargetDividedFrobenius p k n hn hp (wittFiniteTargetKappaIdealMap p k n hn z) =
      wittFiniteTargetComparisonMultiplier p k n hn hp *
        wittFiniteTargetKappaQuotient p k n hn ((wittCoordinateQuotientFrameData p k n).divided z) := by
  have hs := wittCoordinateQuotientIdealElement_surjective p k n z
  obtain ⟨a,rfl⟩ := hs
  have hi := wittFiniteTargetKappaIdealMap_projection p k n hn a
  have hid := congrArg (wittFiniteTargetDividedFrobenius p k n hn hp) hi
  have hd := wittFullToFiniteRestrictedMap_divided p k n hn hp (wittRestrictedKappaIdealElement p k a)
  have hc := congrArg (wittFullToFiniteRestrictedMap p k n hn)
    (wittRestrictedKappa_divided_compatibility p k hp a)
  have hm := map_mul (wittFullToFiniteRestrictedMap p k n hn)
    (wittRestrictedComparisonMultiplier p k hp)
    (wittFinTwoRestrictedKappa p k (wittFinTwoDividedFrobenius p k a))
  have hsrc := congrArg (wittFiniteTargetKappaQuotient p k n hn)
    (wittCoordinateQuotientFrame_projection_divided p k n a)
  have hr := congrArg (fun b : Bn => wittFiniteTargetComparisonMultiplier p k n hn hp * b) hsrc.symm
  exact hid.symm.trans (hd.symm.trans (hc.trans (hm.trans hr)))
end VasiuICM

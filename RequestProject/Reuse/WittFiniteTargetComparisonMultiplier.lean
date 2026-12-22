import RequestProject.Reuse.WittFiniteTargetKappaQuotient
import RequestProject.Reuse.WittFiniteTargetOperators
import RequestProject.Reuse.WittRestrictedComparisonMultiplierUnit

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p:S) - MvPowerSeries.X (0:Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}
local instance finiteComparisonMultiplierLocal : IsLocalRing Q := wittLinearQuotient_isLocalRing p k
local notation "m" => IsLocalRing.maximalIdeal Q
local notation "π" => Ideal.Quotient.mk (Ideal.span {E})
local notation "J" => Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → S))
variable (n : ℕ) (hn : 1≤n)
local notation "Bn" => wittFiniteTargetRestrictedSubring p k n hn
local notation "Rn" => Q ⧸ m^n
-- Mathlib v4.31: state the map through `Ideal.Quotient.commRing`, the structure that
-- `WittVector.map` expects.
local notation "q" => (Ideal.Quotient.mk (m^n) : @RingHom Q Rn _
  (@Semiring.toNonAssocSemiring _ (@CommSemiring.toSemiring _
    (@CommRing.toCommSemiring _ (Ideal.Quotient.commRing (m^n))))))
local notation "Sn" => S ⧸ J^n
local notation "Hn" => Ideal.span {Ideal.Quotient.mk (J^n) E}
variable (hp : 3≤p)

def wittFiniteTargetComparisonMultiplier : Bn :=
  wittFullToFiniteRestrictedMap p k n hn (wittRestrictedComparisonMultiplier p k hp)

theorem wittFiniteTargetComparisonMultiplier_isUnit :
    IsUnit (wittFiniteTargetComparisonMultiplier p k n hn hp) :=
  (wittRestrictedComparisonMultiplier_isUnit p k hp).map (wittFullToFiniteRestrictedMap p k n hn)

theorem wittFiniteTargetComparisonMultiplier_coe :
    (wittFiniteTargetComparisonMultiplier p k n hn hp : WittVector p Rn) =
      WittVector.map q (wittFullComparisonMultiplier p k) := rfl

theorem wittFiniteTargetComparisonMultiplier_verschiebung :
    wittFiniteTargetVerschiebung p k n hn hp (wittFiniteTargetComparisonMultiplier p k n hn hp) =
      wittFiniteTargetKappaQuotient p k n hn (Ideal.Quotient.mk (J^n) E) := by
  have hf := congrArg (wittFullToFiniteRestrictedMap p k n hn)
    (wittRestrictedComparisonMultiplier_verschiebung p k hp)
  have hnatur : wittFullToFiniteRestrictedMap p k n hn
      (wittFinTwoRestrictedVerschiebung p k hp (wittRestrictedComparisonMultiplier p k hp)) =
      wittFiniteTargetVerschiebung p k n hn hp
        (wittFullToFiniteRestrictedMap p k n hn (wittRestrictedComparisonMultiplier p k hp)) := by
    apply Subtype.ext
    exact WittVector.map_verschiebung q
      (wittRestrictedComparisonMultiplier p k hp : WittVector p Q)
  exact hnatur.symm.trans hf
end VasiuICM

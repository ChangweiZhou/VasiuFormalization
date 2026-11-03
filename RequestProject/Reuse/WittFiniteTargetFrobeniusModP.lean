import RequestProject.Reuse.WittFiniteTargetReductionReadbacks
import RequestProject.Reuse.WittRestrictedFrobeniusModP
import RequestProject.Reuse.FrobeniusModPrimeSurjectiveTransport

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "S" => MvPowerSeries (Fin 2) W
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}
local instance finiteModPrimeLocal : IsLocalRing Q := wittLinearQuotient_isLocalRing p k
local notation "m" => IsLocalRing.maximalIdeal Q
variable (n : ℕ) (hn : 1≤n)
local notation "A" => Q ⧸ m^n
local notation "B" => wittFiniteTargetRestrictedSubring p k n hn

theorem wittFiniteTarget_frobenius_mod_p (hp : 3≤p) (w : B) :
    wittFiniteTargetFrobenius p k n hn w - w^p ∈ Ideal.span {(p:B)} := by
  have h := frobeniusModPrime_surjective_transport p _ _
    (wittFinTwoRestrictedFrobenius p k) (wittFiniteTargetFrobenius p k n hn)
    (wittFullToFiniteRestrictedMap p k n hn) (wittFullToFiniteRestrictedMap_surjective p k n hn)
    (wittFullToFiniteRestrictedMap_frobenius p k n hn) (wittRestricted_frobenius_mod_p p k hp)
  exact h w
end VasiuICM

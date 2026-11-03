import RequestProject.Reuse.WittFullToFiniteRestrictedSurjective
import RequestProject.Reuse.WittRestrictedSubringVerschiebung

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p:S) - MvPowerSeries.X (0:Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}
local instance finiteTargetFVLocal : IsLocalRing Q := wittLinearQuotient_isLocalRing p k
local notation "m" => IsLocalRing.maximalIdeal Q

theorem wittFiniteTargetRestrictedSubring_frobenius_mem (n : ℕ) (hn : 1≤n)
    (w : WittVector p (Q ⧸ m^n)) (hw : w ∈ wittFiniteTargetRestrictedSubring p k n hn) :
    WittVector.frobenius w ∈ wittFiniteTargetRestrictedSubring p k n hn := by
  obtain ⟨u,hu⟩ := wittFullToFiniteRestrictedMap_surjective p k n hn ⟨w,hw⟩
  have he := congrArg (fun z : wittFiniteTargetRestrictedSubring p k n hn =>
    (z : WittVector p (Q ⧸ m^n))) hu
  change WittVector.map (Ideal.Quotient.mk (m^n)) (u : WittVector p Q) = w at he
  have hm := wittFullToFiniteRestricted_mem p k n hn (WittVector.frobenius (u : WittVector p Q))
    (wittFinTwoRestrictedSubring_frobenius_mem p k u u.property)
  rw [(WittVector.frobenius_isPoly p).map, he] at hm
  exact hm

theorem wittFiniteTargetRestrictedSubring_verschiebung_mem (hp : 3≤p) (n : ℕ) (hn : 1≤n)
    (w : WittVector p (Q ⧸ m^n)) (hw : w ∈ wittFiniteTargetRestrictedSubring p k n hn) :
    WittVector.verschiebung w ∈ wittFiniteTargetRestrictedSubring p k n hn := by
  obtain ⟨u,hu⟩ := wittFullToFiniteRestrictedMap_surjective p k n hn ⟨w,hw⟩
  have he := congrArg (fun z : wittFiniteTargetRestrictedSubring p k n hn =>
    (z : WittVector p (Q ⧸ m^n))) hu
  change WittVector.map (Ideal.Quotient.mk (m^n)) (u : WittVector p Q) = w at he
  have hm := wittFullToFiniteRestricted_mem p k n hn (WittVector.verschiebung (u : WittVector p Q))
    (wittFinTwoRestrictedSubring_verschiebung_mem p k hp u u.property)
  rw [WittVector.map_verschiebung, he] at hm
  exact hm
end VasiuICM

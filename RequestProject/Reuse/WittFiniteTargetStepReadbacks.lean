import RequestProject.Reuse.WittFiniteTargetStepMap

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p:S) - MvPowerSeries.X (0:Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}
local instance finiteStepReadbackLocal : IsLocalRing Q := wittLinearQuotient_isLocalRing p k
local notation "m" => IsLocalRing.maximalIdeal Q
variable (n : ℕ) (hn : 1≤n)

local notation "Bn" => wittFiniteTargetRestrictedSubring p k n hn
local notation "Bn1" => wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))

theorem wittFiniteTargetStepMap_full (w : wittFinTwoRestrictedSubring p k) :
    wittFiniteTargetStepMap p k n hn
      (wittFullToFiniteRestrictedMap p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)) w) =
        wittFullToFiniteRestrictedMap p k n hn w := by
  apply Subtype.ext
  exact wittFiniteTargetStep_map_full p k n w

theorem wittFiniteTargetStepMap_surjective : Function.Surjective (wittFiniteTargetStepMap p k n hn) := by
  intro w
  obtain ⟨u,hu⟩ := wittFullToFiniteRestrictedMap_surjective p k n hn w
  refine ⟨wittFullToFiniteRestrictedMap p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)) u,?_⟩
  rw [wittFiniteTargetStepMap_full,hu]

theorem wittFiniteTargetStepMap_frobenius (w : Bn1) :
    wittFiniteTargetStepMap p k n hn
      (wittFiniteTargetFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)) w) =
        wittFiniteTargetFrobenius p k n hn (wittFiniteTargetStepMap p k n hn w) := by
  apply Subtype.ext
  exact (WittVector.frobenius_isPoly p).map (wittTargetMaximalQuotientStep p k n)
    (w : WittVector p (Q ⧸ m^(n+1)))

theorem wittFiniteTargetStepMap_verschiebung (hp : 3≤p) (w : Bn1) :
    wittFiniteTargetStepMap p k n hn
      (wittFiniteTargetVerschiebung p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)) hp w) =
        wittFiniteTargetVerschiebung p k n hn hp (wittFiniteTargetStepMap p k n hn w) := by
  apply Subtype.ext
  exact WittVector.map_verschiebung (wittTargetMaximalQuotientStep p k n)
    (w : WittVector p (Q ⧸ m^(n+1)))

theorem wittFiniteTargetStepMap_constantCoeff (w : Bn1) :
    wittFiniteTargetConstantCoeff p k n hn (wittFiniteTargetStepMap p k n hn w) =
      wittTargetMaximalQuotientStep p k n
        (wittFiniteTargetConstantCoeff p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)) w) := rfl
end VasiuICM

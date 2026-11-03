import RequestProject.Reuse.WittFiniteTargetFrameData
import RequestProject.Reuse.WittTargetMaximalQuotientStep

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p:S) - MvPowerSeries.X (0:Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}
local instance finiteStepMapLocal : IsLocalRing Q := wittLinearQuotient_isLocalRing p k
local notation "m" => IsLocalRing.maximalIdeal Q
variable (n : ℕ) (hn : 1≤n)

theorem wittFiniteTargetStep_map_full (w : WittVector p Q) :
    WittVector.map (wittTargetMaximalQuotientStep p k n)
      (WittVector.map (Ideal.Quotient.mk (m^(n+1))) w) =
        WittVector.map (Ideal.Quotient.mk (m^n)) w := by
  apply WittVector.ext
  intro i
  simp only [WittVector.map_coeff,wittTargetMaximalQuotientStep_mk]

theorem wittFiniteTargetStep_mem
    (w : WittVector p (Q ⧸ m^(n+1)))
    (hw : w ∈ wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) :
    WittVector.map (wittTargetMaximalQuotientStep p k n) w ∈ wittFiniteTargetRestrictedSubring p k n hn := by
  obtain ⟨u,hu⟩ := wittFullToFiniteRestrictedMap_surjective p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)) ⟨w,hw⟩
  have he := congrArg (fun z : wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)) =>
    (z : WittVector p (Q ⧸ m^(n+1)))) hu
  change WittVector.map (Ideal.Quotient.mk (m^(n+1))) (u : WittVector p Q) = w at he
  rw [← he,wittFiniteTargetStep_map_full]
  exact wittFullToFiniteRestricted_mem p k n hn u u.property

def wittFiniteTargetStepMap :
    wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)) →+*
      wittFiniteTargetRestrictedSubring p k n hn :=
  ((WittVector.map (wittTargetMaximalQuotientStep p k n)).comp
    (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))).subtype).codRestrict
      (wittFiniteTargetRestrictedSubring p k n hn)
      (fun w => wittFiniteTargetStep_mem p k n hn w w.property)

theorem wittFiniteTargetStepMap_coe
    (w : wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) :
    (wittFiniteTargetStepMap p k n hn w : WittVector p (Q ⧸ m^n)) =
      WittVector.map (wittTargetMaximalQuotientStep p k n) (w : WittVector p (Q ⧸ m^(n+1))) := rfl
end VasiuICM

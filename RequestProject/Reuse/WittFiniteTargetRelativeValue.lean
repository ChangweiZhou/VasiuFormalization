import RequestProject.Reuse.WittFiniteTargetStepKernelShift

-- Mathlib v4.31: unfolding these Witt quotient maps is slower.
set_option maxHeartbeats 1000000

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p:S) - MvPowerSeries.X (0:Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}
local instance finiteRelativeValueLocal : IsLocalRing Q := wittLinearQuotient_isLocalRing p k
local notation "m" => IsLocalRing.maximalIdeal Q
variable (n : ℕ) (hn : 1≤n)
local notation "Bup" => wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
local notation "K" => RingHom.ker (wittFiniteTargetStepMap p k n hn)
local notation "WF" => RingHom.ker (WittVector.map (wittTargetMaximalQuotientStep p k n) :
      WittVector p (Q ⧸ m^(n+1)) →+* WittVector p (Q ⧸ m^n))

def wittFiniteTargetRelativeDividedValue (z : K) : K := by
  let t := wittTargetRelativeKernelDividedFrobenius p k n hn
    (wittFiniteTargetStepKernelToFull p k n hn z)
  have ht := wittFiniteTargetStepKernel_shift_restricted p k n hn z
  rw [← wittFiniteTargetResidue_kernel p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))] at ht
  have hb := wittSectionRestricted_mem_of_restricted p _ k
    (wittFiniteTargetResidue p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))
    (wittFiniteTargetSection p k (n+1)) (t : WittVector p (Q ⧸ m^(n+1))) (by exact ht)
  refine ⟨⟨t,hb⟩, ?_⟩
  apply Subtype.ext
  exact t.property

theorem wittFiniteTargetRelativeDividedValue_coe (z : K) :
    ((wittFiniteTargetRelativeDividedValue p k n hn z : Bup) : WittVector p (Q ⧸ m^(n+1))) =
      (wittTargetRelativeKernelDividedFrobenius p k n hn
        (wittFiniteTargetStepKernelToFull p k n hn z) : WittVector p (Q ⧸ m^(n+1))) := rfl
end VasiuICM

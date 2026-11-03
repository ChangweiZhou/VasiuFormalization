import RequestProject.Reuse.WittFiniteTargetRelativeDivided

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p:S) - MvPowerSeries.X (0:Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}
local instance finiteRelativeCompatibilityLocal : IsLocalRing Q := wittLinearQuotient_isLocalRing p k
local notation "m" => IsLocalRing.maximalIdeal Q
variable (n : ℕ) (hn : 1≤n)
local notation "Bup" => wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
local notation "K" => RingHom.ker (wittFiniteTargetStepMap p k n hn)
local notation "WF" => RingHom.ker (WittVector.map (wittTargetMaximalQuotientStep p k n) :
      WittVector p (Q ⧸ m^(n+1)) →+* WittVector p (Q ⧸ m^n))

theorem wittFiniteTargetStepKernelToFull_injective :
    Function.Injective (wittFiniteTargetStepKernelToFull p k n hn) := by
  intro z w h
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun t : WF => (t : WittVector p (Q ⧸ m^(n+1)))) h

theorem wittFiniteTargetStepKernelToFull_zero :
    wittFiniteTargetStepKernelToFull p k n hn (0:K) = 0 := by
  apply Subtype.ext
  rfl

theorem wittFiniteTargetRelativeDivided_semiconj :
    Function.Semiconj (wittFiniteTargetStepKernelToFull p k n hn)
      (wittFiniteTargetRelativeDivided p k n hn)
      (wittTargetRelativeKernelDividedFrobenius p k n hn) := by
  intro z
  apply Subtype.ext
  exact wittFiniteTargetRelativeDividedValue_coe p k n hn z

theorem wittFiniteTargetRelativeDivided_iterate_square (z : K) (r : ℕ) :
    wittFiniteTargetStepKernelToFull p k n hn ((wittFiniteTargetRelativeDivided p k n hn)^[r] z) =
      (wittTargetRelativeKernelDividedFrobenius p k n hn)^[r]
        (wittFiniteTargetStepKernelToFull p k n hn z) :=
  (wittFiniteTargetRelativeDivided_semiconj p k n hn).iterate_right r z
end VasiuICM

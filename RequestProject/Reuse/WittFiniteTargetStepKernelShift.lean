import RequestProject.Reuse.WittFiniteTargetStepKernelRestricted

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p:S) - MvPowerSeries.X (0:Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}
local instance finiteStepKernelShiftLocal : IsLocalRing Q := wittLinearQuotient_isLocalRing p k
local notation "m" => IsLocalRing.maximalIdeal Q
variable (n : ℕ) (hn : 1≤n)
local notation "Bup" => wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))

theorem wittFiniteTargetStepKernel_shift_restricted
    (z : RingHom.ker (wittFiniteTargetStepMap p k n hn)) :
    (wittTargetRelativeKernelDividedFrobenius p k n hn
      (wittFiniteTargetStepKernelToFull p k n hn z) : WittVector p (Q ⧸ m^(n+1))) ∈
      wittRestrictedIdeal p (Q ⧸ m^(n+1))
        (Ideal.map (Ideal.Quotient.mk (m^(n+1)) : Q →+* (Q ⧸ m^(n+1))) m) :=
  wittTargetRelativeKernelDividedFrobenius_restricted p k n hn
    (wittFiniteTargetStepKernelToFull p k n hn z)
    (wittFiniteTargetStepKernel_restricted p k n hn z)

theorem wittFiniteTargetStepKernel_shift_nilpotent
    (z : RingHom.ker (wittFiniteTargetStepMap p k n hn)) :
    ∃ r : ℕ, ((wittTargetRelativeKernelDividedFrobenius p k n hn)^[r])
      (wittFiniteTargetStepKernelToFull p k n hn z) = 0 :=
  wittTargetRelativeKernelDividedFrobenius_locally_nilpotent p k n hn
    (wittFiniteTargetStepKernelToFull p k n hn z)
    (wittFiniteTargetStepKernel_restricted p k n hn z)
end VasiuICM

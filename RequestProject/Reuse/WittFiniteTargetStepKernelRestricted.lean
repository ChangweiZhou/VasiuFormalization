import RequestProject.Reuse.WittFiniteTargetStepResidue
import RequestProject.Reuse.WittSectionRestrictedZeroResidue
import RequestProject.Reuse.WittTargetRelativeRestrictedShift

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p:S) - MvPowerSeries.X (0:Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}
local instance finiteStepKernelRestrictedLocal : IsLocalRing Q := wittLinearQuotient_isLocalRing p k
local notation "m" => IsLocalRing.maximalIdeal Q
variable (n : ℕ) (hn : 1≤n)
local notation "Bup" => wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))

def wittFiniteTargetStepKernelToFull (z : RingHom.ker (wittFiniteTargetStepMap p k n hn)) :
    RingHom.ker (WittVector.map (wittTargetMaximalQuotientStep p k n) :
      WittVector p (Q ⧸ m^(n+1)) →+* WittVector p (Q ⧸ m^n)) :=
  ⟨((z : Bup) : WittVector p (Q ⧸ m^(n+1))), by
    have h := congrArg (fun w : wittFiniteTargetRestrictedSubring p k n hn =>
      (w : WittVector p (Q ⧸ m^n))) z.property
    exact h⟩

theorem wittFiniteTargetStepKernel_restricted (z : RingHom.ker (wittFiniteTargetStepMap p k n hn)) :
    (wittFiniteTargetStepKernelToFull p k n hn z : WittVector p (Q ⧸ m^(n+1))) ∈
      wittRestrictedIdeal p (Q ⧸ m^(n+1))
        (Ideal.map (Ideal.Quotient.mk (m^(n+1)) : Q →+* (Q ⧸ m^(n+1))) m) := by
  have hzero : WittVector.map (wittFiniteTargetResidue p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))
      ((z : Bup) : WittVector p (Q ⧸ m^(n+1))) = 0 := by
    rw [← wittFiniteTargetStep_witt_residue p k n hn]
    have hz : WittVector.map (wittTargetMaximalQuotientStep p k n)
        ((z : Bup) : WittVector p (Q ⧸ m^(n+1))) = 0 :=
      congrArg (fun w : wittFiniteTargetRestrictedSubring p k n hn =>
        (w : WittVector p (Q ⧸ m^n))) z.property
    rw [hz,map_zero]
  have h := wittSectionRestricted_restricted_of_residue_zero p _ k
    (wittFiniteTargetResidue p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))
    (wittFiniteTargetSection p k (n+1))
    (wittFiniteTargetSection_splitting p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))
    ((z : Bup) : WittVector p (Q ⧸ m^(n+1))) (z : Bup).property hzero
  rw [wittFiniteTargetResidue_kernel] at h
  exact h
end VasiuICM

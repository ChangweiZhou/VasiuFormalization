import RequestProject.Reuse.WittFiniteTargetRelativeDivided
import RequestProject.Reuse.WittFiniteTargetTeichmullerFrobenius
import RequestProject.Reuse.WittFrobeniusTailRelation

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p:S) - MvPowerSeries.X (0:Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}
local instance finiteRelativeRelationLocal : IsLocalRing Q := wittLinearQuotient_isLocalRing p k
local notation "m" => IsLocalRing.maximalIdeal Q
variable (n : ℕ) (hn : 1≤n)
local notation "Bup" => wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
local notation "K" => RingHom.ker (wittFiniteTargetStepMap p k n hn)
local notation "WF" => RingHom.ker (WittVector.map (wittTargetMaximalQuotientStep p k n) :
      WittVector p (Q ⧸ m^(n+1)) →+* WittVector p (Q ⧸ m^n))

theorem wittFiniteTargetRelativeDivided_frobenius_relation (z : K) :
    wittFiniteTargetFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)) (z:Bup) =
      (p:Bup) * (wittFiniteTargetRelativeDivided p k n hn z : Bup) := by
  have hc := (wittRelativeMapKernel_coeff_iff p _ _ (wittTargetMaximalQuotientStep p k n)
    (wittFiniteTargetStepKernelToFull p k n hn z : WittVector p (Q ⧸ m^(n+1)))).mp
    (wittFiniteTargetStepKernelToFull p k n hn z).property 0
  have hs : (((z:Bup) : WittVector p (Q ⧸ m^(n+1))).coeff 0)^2=0 := by
    have h := wittTargetMaximalQuotientStep_kernel_mul_zero p k n hn
      ⟨_,hc⟩ ⟨_,hc⟩
    simpa only [pow_two] using! h
  have hp0 := pow_eq_zero_of_le (Fact.out : p.Prime).two_le hs
  have hF := wittFiniteTarget_frobenius_teichmuller p k (n+1)
    (((z:Bup) : WittVector p (Q ⧸ m^(n+1))).coeff 0)
  have he := congrArg (WittVector.teichmuller p) hp0
  have hz := WittVector.teichmuller_zero (p:=p) (R:=Q ⧸ m^(n+1))
  have hF0 := hF.trans (he.trans hz)
  have h := wittFrobenius_eq_prime_mul_shift p _
    ((z:Bup) : WittVector p (Q ⧸ m^(n+1))) hF0
  have ht : ((wittFiniteTargetRelativeDivided p k n hn z : Bup) : WittVector p (Q ⧸ m^(n+1))) =
      (((z:Bup) : WittVector p (Q ⧸ m^(n+1))).shift 1) := by
    apply WittVector.ext
    intro i
    have h1 := wittFiniteTargetRelativeDivided_coeff p k n hn z i
    have h2 := WittVector.shift_coeff ((z:Bup) : WittVector p (Q ⧸ m^(n+1))) 1 i
    have h3 := congrArg (fun j => (((z:Bup) : WittVector p (Q ⧸ m^(n+1))).coeff j)) (Nat.add_comm i 1)
    exact h1.trans (h3.trans h2.symm)
  have hm := congrArg (fun w : WittVector p (Q ⧸ m^(n+1)) => (p:WittVector p (Q ⧸ m^(n+1))) * w) ht.symm
  have hfinal := h.trans hm
  exact Subtype.ext hfinal
end VasiuICM

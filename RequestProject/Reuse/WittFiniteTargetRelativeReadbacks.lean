import RequestProject.Reuse.WittFiniteTargetRelativeCompatibility

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p:S) - MvPowerSeries.X (0:Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}
local instance finiteRelativeReadbacksLocal : IsLocalRing Q := wittLinearQuotient_isLocalRing p k
local notation "m" => IsLocalRing.maximalIdeal Q
variable (n : ℕ) (hn : 1≤n)
local notation "Bup" => wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
local notation "K" => RingHom.ker (wittFiniteTargetStepMap p k n hn)
local notation "WF" => RingHom.ker (WittVector.map (wittTargetMaximalQuotientStep p k n) :
      WittVector p (Q ⧸ m^(n+1)) →+* WittVector p (Q ⧸ m^n))

theorem wittFiniteTargetRelativeDivided_locally_nilpotent (z : K) :
    ∃ r : ℕ, ((wittFiniteTargetRelativeDivided p k n hn)^[r]) z = 0 := by
  have hd := wittFiniteTargetStepKernel_shift_nilpotent p k n hn z
  obtain ⟨r,hr⟩ := hd
  have hi := wittFiniteTargetRelativeDivided_iterate_square p k n hn z r
  have hz := wittFiniteTargetStepKernelToFull_zero p k n hn
  exact ⟨r, wittFiniteTargetStepKernelToFull_injective p k n hn
    (hi.trans (hr.trans hz.symm))⟩

theorem wittFiniteTargetRelativeDivided_ordinary (hp : 3≤p)
    (z : RingHom.ker (wittFiniteTargetConstantCoeff p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))))
    (hz : (z : Bup) ∈ RingHom.ker (wittFiniteTargetStepMap p k n hn)) :
    (wittFiniteTargetRelativeDivided p k n hn ⟨z,hz⟩ : Bup) =
      wittFiniteTargetDividedFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)) hp z := by
  apply Subtype.ext
  apply WittVector.ext
  intro i
  rfl
end VasiuICM

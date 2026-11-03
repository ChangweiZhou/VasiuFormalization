import RequestProject.Reuse.WittFiniteTargetRelativeValue

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p:S) - MvPowerSeries.X (0:Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}
local instance finiteRelativeLawsLocal : IsLocalRing Q := wittLinearQuotient_isLocalRing p k
local notation "m" => IsLocalRing.maximalIdeal Q
variable (n : ℕ) (hn : 1≤n)
local notation "Bup" => wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
local notation "K" => RingHom.ker (wittFiniteTargetStepMap p k n hn)
local notation "WF" => RingHom.ker (WittVector.map (wittTargetMaximalQuotientStep p k n) :
      WittVector p (Q ⧸ m^(n+1)) →+* WittVector p (Q ⧸ m^n))

theorem wittFiniteTargetRelativeDividedValue_add (z w : K) :
    let added := z+w
    wittFiniteTargetRelativeDividedValue p k n hn added =
      wittFiniteTargetRelativeDividedValue p k n hn z + wittFiniteTargetRelativeDividedValue p k n hn w := by
  dsimp only
  apply Subtype.ext
  apply Subtype.ext
  let added := z+w
  have hL := wittFiniteTargetRelativeDividedValue_coe p k n hn added
  have hZ := wittFiniteTargetRelativeDividedValue_coe p k n hn z
  have hW := wittFiniteTargetRelativeDividedValue_coe p k n hn w
  have hA := congrArg (fun t : WF => (t : WittVector p (Q ⧸ m^(n+1))))
    ((wittTargetRelativeKernelDividedFrobenius p k n hn).map_add
      (wittFiniteTargetStepKernelToFull p k n hn z) (wittFiniteTargetStepKernelToFull p k n hn w))
  exact hL.trans (hA.trans (congrArg₂ (·+·) hZ.symm hW.symm))

theorem wittFiniteTargetRelativeDividedValue_smul (a : Bup) (z : K) :
    let scaled := a • z
    wittFiniteTargetRelativeDividedValue p k n hn scaled =
      wittFiniteTargetFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)) a •
        wittFiniteTargetRelativeDividedValue p k n hn z := by
  dsimp only
  apply Subtype.ext
  apply Subtype.ext
  let scaled := a • z
  have hL := wittFiniteTargetRelativeDividedValue_coe p k n hn scaled
  have hZ := wittFiniteTargetRelativeDividedValue_coe p k n hn z
  have hA := congrArg (fun t : WF => (t : WittVector p (Q ⧸ m^(n+1))))
    ((wittTargetRelativeKernelDividedFrobenius p k n hn).map_smulₛₗ
      (a : WittVector p (Q ⧸ m^(n+1))) (wittFiniteTargetStepKernelToFull p k n hn z))
  exact hL.trans (hA.trans (congrArg (fun w : WittVector p (Q ⧸ m^(n+1)) =>
    WittVector.frobenius (a : WittVector p (Q ⧸ m^(n+1))) * w) hZ.symm))
end VasiuICM

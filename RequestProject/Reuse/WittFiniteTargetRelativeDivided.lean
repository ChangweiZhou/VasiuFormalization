import RequestProject.Reuse.WittFiniteTargetRelativeLaws

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p:S) - MvPowerSeries.X (0:Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}
local instance finiteRelativeDividedLocal : IsLocalRing Q := wittLinearQuotient_isLocalRing p k
local notation "m" => IsLocalRing.maximalIdeal Q
variable (n : ℕ) (hn : 1≤n)
local notation "Bup" => wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
local notation "K" => RingHom.ker (wittFiniteTargetStepMap p k n hn)
local notation "WF" => RingHom.ker (WittVector.map (wittTargetMaximalQuotientStep p k n) :
      WittVector p (Q ⧸ m^(n+1)) →+* WittVector p (Q ⧸ m^n))

def wittFiniteTargetRelativeDivided :
    K →ₛₗ[wittFiniteTargetFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))] K where
  toFun := wittFiniteTargetRelativeDividedValue p k n hn
  map_add' := wittFiniteTargetRelativeDividedValue_add p k n hn
  map_smul' := wittFiniteTargetRelativeDividedValue_smul p k n hn

theorem wittFiniteTargetRelativeDivided_coeff (z : K) (i : ℕ) :
    (((wittFiniteTargetRelativeDivided p k n hn z : K) : Bup) : WittVector p (Q ⧸ m^(n+1))).coeff i =
      ((z : Bup) : WittVector p (Q ⧸ m^(n+1))).coeff (i+1) := rfl
end VasiuICM

import RequestProject.Reuse.WittFiniteTargetStepReadbacks

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p:S) - MvPowerSeries.X (0:Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}
local instance finiteStepResidueLocal : IsLocalRing Q := wittLinearQuotient_isLocalRing p k
local notation "m" => IsLocalRing.maximalIdeal Q
variable (n : ℕ) (hn : 1≤n)

theorem wittFiniteTargetStep_residue (x : Q ⧸ m^(n+1)) :
    wittFiniteTargetResidue p k n hn (wittTargetMaximalQuotientStep p k n x) =
      wittFiniteTargetResidue p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)) x := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [wittTargetMaximalQuotientStep_mk,wittFiniteTargetResidue_mk,wittFiniteTargetResidue_mk]

theorem wittFiniteTargetStep_witt_residue (w : WittVector p (Q ⧸ m^(n+1))) :
    WittVector.map (wittFiniteTargetResidue p k n hn)
      (WittVector.map (wittTargetMaximalQuotientStep p k n) w) =
    WittVector.map (wittFiniteTargetResidue p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) w := by
  apply WittVector.ext
  intro i
  simp only [WittVector.map_coeff,wittFiniteTargetStep_residue]
end VasiuICM

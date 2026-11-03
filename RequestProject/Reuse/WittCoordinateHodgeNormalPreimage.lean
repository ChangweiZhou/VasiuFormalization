import RequestProject.Reuse.QuotientHodgeNormalStatement
import RequestProject.Reuse.WittCoordinateQuotientFrame
import RequestProject.Reuse.WittCoordinateQuotientLocal

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "J" => Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → S))
local notation "E" => ((p:S) - MvPowerSeries.X (0:Fin 2))
variable (n : ℕ) (l t : Type*) [Fintype l] [Fintype t]
local notation "A" => S ⧸ J^(n+1)
local notation "H" => Ideal.span {Ideal.Quotient.mk (J^(n+1)) E}

theorem wittCoordinateHodge_exists_normalPreimage :
    QuotientHodgeNormalStatement A H l t := by
  have hlocal := wittCoordinateQuotient_local p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
  letI : Nontrivial A := hlocal.1
  letI : IsLocalRing A := hlocal.2
  exact localQuotientHodgeNormalStatement A H l t
    (le_trans le_sup_left (wittCoordinateQuotientFrameData p k (n+1)).jacobson)
end VasiuICM

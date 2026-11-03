import RequestProject.Reuse.QuotientHodgeRestrictionStatement
import RequestProject.Reuse.WittCoordinatePrincipalAuxiliaryDividedRestriction
import RequestProject.Reuse.WittCoordinateQuotientLocal

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "J" => Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → S))
local notation "E" => ((p:S) - MvPowerSeries.X (0:Fin 2))
variable (n : ℕ) (hn : 1 ≤ n) (l t : Type*) [Fintype l] [Fintype t]
local notation "A" => S ⧸ J^(n+1)
local notation "H" => Ideal.span {Ideal.Quotient.mk (J^(n+1)) E}
local notation "I" => H ⊔ Ideal.map (Ideal.Quotient.mk (J^(n+1))) (J^n)
local notation "σ" => wittCoordinateQuotientFrobenius p k (n+1)
local notation "δI" => wittCoordinateAuxiliaryDivided p k n hn

theorem wittCoordinateHodge_restriction :
    QuotientHodgeRestrictionStatement A H I (show H ≤ I from le_sup_left) l t σ ((wittCoordinateQuotientFrameData p k (n+1)).divided) δI := by
  have hlocal := wittCoordinateQuotient_local p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
  letI : Nontrivial A := hlocal.1
  letI : IsLocalRing A := hlocal.2
  exact localQuotientHodgeRestrictionStatement A H I (show H ≤ I from le_sup_left) l t σ ((wittCoordinateQuotientFrameData p k (n+1)).divided) δI
    (le_trans le_sup_left (wittCoordinateQuotientFrameData p k (n+1)).jacobson)
    (wittCoordinatePrincipalAuxiliary_divided_restriction p k n hn)
    (principalIdealGenerator A (Ideal.Quotient.mk (J^(n+1)) E))
    (regularPrincipalDividedFrobenius_generator A (Ideal.Quotient.mk (J^(n+1)) E)
      (wittCoordinateQuotient_relation_regular p k (n+1)) σ)
end VasiuICM

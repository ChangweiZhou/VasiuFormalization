import RequestProject.Reuse.PowerSeriesVariableQuotientLocal
import Mathlib.RingTheory.WittVector.DiscreteValuationRing

namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "J" => Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → S))

theorem wittCoordinateQuotient_local (n : ℕ) (hn : 1 ≤ n) :
    Nontrivial (S ⧸ J^n) ∧ IsLocalRing (S ⧸ J^n) :=
  powerSeries_variableQuotient_local (Fin 2) (WittVector p k) n hn

end VasiuICM

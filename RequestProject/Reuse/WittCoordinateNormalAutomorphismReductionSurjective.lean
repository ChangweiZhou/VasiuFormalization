import RequestProject.Reuse.WittCoordinateNormalAutomorphismLift
import RequestProject.Reuse.FiniteCoordinateAutomorphismReductionUnique
import RequestProject.Reuse.WittCoordinateMatrixLift
import RequestProject.Reuse.FiniteCoordinateAutomorphismReduction

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "J" => Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → S))
variable (n : ℕ) (hn : 1 ≤ n) (l t : Type*) [Fintype l] [Fintype t]
local notation "A" => S ⧸ J^(n+1)
local notation "B" => S ⧸ J^n
local notation "r" => wittCoordinateQuotientStep p k n
local notation "P" => ((l → A) × (t → A))
local notation "PB" => ((l → B) × (t → B))

include hn

theorem wittCoordinateNormalAutomorphismReduction_surjective :
    Function.Surjective (finiteCoordinateAutomorphismReduction A B r l t) := by
  intro V
  have hex := wittCoordinateNormalAutomorphism_exists_lift p k n hn l t V
  rcases hex with ⟨U, hU⟩
  exact ⟨U, finiteCoordinateAutomorphismReduction_eq_of_readback A B r l t U V hU⟩

end VasiuICM

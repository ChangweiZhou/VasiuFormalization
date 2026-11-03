import RequestProject.Reuse.SquareZeroBasisAutomorphismLift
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

theorem wittCoordinateNormalAutomorphism_exists_lift (V : PB ≃ₗ[B] PB) :
    ∃ U : P ≃ₗ[A] P, ∀ v : P,
      finiteCoordinateReduction A B r l t (U v) = V (finiteCoordinateReduction A B r l t v) :=
  squareZeroBasisAutomorphism_exists_lift A B r P PB (l ⊕ t)
    ((Pi.basisFun A l).prod (Pi.basisFun A t))
    ((Pi.basisFun B l).prod (Pi.basisFun B t))
    (finiteCoordinateReduction A B r l t)
    (wittCoordinateQuotientStep_surjective p k n)
    (wittCoordinateQuotientStep_kernel_mul p k n hn)
    (finiteCoordinateReduction_basis A B r l t) V

end VasiuICM

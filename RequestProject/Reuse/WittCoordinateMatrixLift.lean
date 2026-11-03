import RequestProject.Reuse.WittCoordinateAuxiliaryProjection
import RequestProject.Reuse.SquareZeroSurjectionMatrixLift

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "J" => Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → S))

theorem wittCoordinateQuotientStep_kernel_mul (n : ℕ) (hn : 1 ≤ n)
    (x y : S ⧸ J^(n+1)) (hx : wittCoordinateQuotientStep p k n x = 0)
    (hy : wittCoordinateQuotientStep p k n y = 0) : x*y = 0 := by
  have hx' : x ∈ Ideal.map (Ideal.Quotient.mk (J^(n+1))) (J^n) := by
    rw [← wittCoordinateQuotientStep_kernel]
    exact hx
  have hy' : y ∈ Ideal.map (Ideal.Quotient.mk (J^(n+1))) (J^n) := by
    rw [← wittCoordinateQuotientStep_kernel]
    exact hy
  exact wittCoordinateAuxiliaryKernel_mul_zero p k n hn ⟨x,hx'⟩ ⟨y,hy'⟩

theorem wittCoordinateQuotientStep_matrix_lift (n : ℕ) (hn : 1 ≤ n)
    (ι : Type*) [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (S ⧸ J^n)) (hM : IsUnit M) :
    ∃ L : Matrix ι ι (S ⧸ J^(n+1)), L.map (wittCoordinateQuotientStep p k n) = M ∧ IsUnit L :=
  squareZeroSurjection_matrix_lift _ _ _ (wittCoordinateQuotientStep_surjective p k n)
    (wittCoordinateQuotientStep_kernel_mul p k n hn) ι M hM

end VasiuICM

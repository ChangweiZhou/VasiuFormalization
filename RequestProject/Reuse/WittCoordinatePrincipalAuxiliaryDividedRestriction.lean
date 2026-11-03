import RequestProject.Reuse.IdealNormalIdealEnlargementOperators
import RequestProject.Reuse.WittCoordinateAuxiliaryFrame
import RequestProject.Reuse.WittCoordinatePrincipalNormalRecovery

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
local notation "P" => ((l → A) × (t → A))
local notation "σ" => wittCoordinateQuotientFrobenius p k (n+1)

theorem wittCoordinatePrincipalAuxiliary_divided_restriction (z : ↥H) :
    wittCoordinateAuxiliaryDivided p k n hn (⟨(z:A),(show H ≤ I from le_sup_left) z.property⟩ : ↥I) =
      (wittCoordinateQuotientFrameData p k (n+1)).divided z := by
  have hz : (⟨(z:A),(show H ≤ I from le_sup_left) z.property⟩ : ↥I) = submoduleSupAddition A A H (Ideal.map (Ideal.Quotient.mk (J^(n+1))) (J^n)) (z,0) := by
    apply Subtype.ext
    change (z:A) = (z:A) + 0
    exact (add_zero _).symm
  rw [hz]
  exact wittCoordinateAuxiliaryDivided_left p k n hn z

end VasiuICM

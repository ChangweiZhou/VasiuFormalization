import RequestProject.Reuse.WittCoordinateAuxiliaryTheta
import RequestProject.Reuse.IdealNormalGeneration

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "J" => Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → S))

def wittCoordinateAuxiliaryGenerator (n : ℕ) :
    ↥(Ideal.span {Ideal.Quotient.mk (J^(n+1)) E} ⊔ Ideal.map (Ideal.Quotient.mk (J^(n+1))) (J^n)) :=
  submoduleSupAddition _ _ _ _ (principalIdealGenerator _ (Ideal.Quotient.mk (J^(n+1)) E),0)

theorem wittCoordinateAuxiliaryGenerator_divided (n : ℕ) (hn : 1 ≤ n) :
    (wittCoordinateAuxiliaryFrameData p k n hn).divided (wittCoordinateAuxiliaryGenerator p k n) = 1 := by
  change wittCoordinateAuxiliaryDivided p k n hn _ = 1
  dsimp only [wittCoordinateAuxiliaryGenerator]
  rw [wittCoordinateAuxiliaryDivided_left]
  exact regularPrincipalDividedFrobenius_generator _ _ _ _

theorem wittCoordinateAuxiliaryNormal_span (n : ℕ) (hn : 1 ≤ n)
    (l t : Type*) [Fintype l] [Fintype t]
    (U : ((l → S ⧸ J^(n+1)) × (t → S ⧸ J^(n+1))) ≃ₗ[S ⧸ J^(n+1)]
      ((l → S ⧸ J^(n+1)) × (t → S ⧸ J^(n+1)))) :
    Submodule.span (S ⧸ J^(n+1)) (Set.range (idealNormalDivided _ _ _
      (wittCoordinateAuxiliaryFrameData p k n hn).divided l t U)) = ⊤ :=
  idealNormalDivided_span_range _ _ _ _ l t (wittCoordinateAuxiliaryGenerator p k n)
    (wittCoordinateAuxiliaryGenerator_divided p k n hn) U

end VasiuICM

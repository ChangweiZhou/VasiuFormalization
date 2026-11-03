import RequestProject.Reuse.WittCoordinateQuotientOverlap
import RequestProject.Reuse.SemilinearSupZeroExtension

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "J" => Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → S))

def wittCoordinateAuxiliaryDivided (n : ℕ) (hn : 1 ≤ n) :
    ↥(Ideal.span {Ideal.Quotient.mk (J^(n+1)) E} ⊔ Ideal.map (Ideal.Quotient.mk (J^(n+1))) (J^n))
      →ₛₗ[wittCoordinateQuotientFrobenius p k (n+1)] (S ⧸ J^(n+1)) :=
  semilinearSupZeroExtension _ _ _ _ _ _ (wittCoordinateQuotientFrameData p k (n+1)).divided
    (wittCoordinateQuotient_overlap_divided_zero p k n hn)

theorem wittCoordinateAuxiliaryDivided_add (n : ℕ) (hn : 1 ≤ n)
    (z : Ideal.span {Ideal.Quotient.mk (J^(n+1)) E})
    (t : Ideal.map (Ideal.Quotient.mk (J^(n+1))) (J^n)) :
    wittCoordinateAuxiliaryDivided p k n hn (submoduleSupAddition _ _ _ _ (z,t)) =
      (wittCoordinateQuotientFrameData p k (n+1)).divided z :=
  semilinearSupZeroExtension_add _ _ _ _ _ _ _ _ z t

theorem wittCoordinateAuxiliaryDivided_left (n : ℕ) (hn : 1 ≤ n)
    (z : Ideal.span {Ideal.Quotient.mk (J^(n+1)) E}) :
    wittCoordinateAuxiliaryDivided p k n hn (submoduleSupAddition _ _ _ _ (z,0)) =
      (wittCoordinateQuotientFrameData p k (n+1)).divided z :=
  wittCoordinateAuxiliaryDivided_add p k n hn z 0

theorem wittCoordinateAuxiliaryDivided_right (n : ℕ) (hn : 1 ≤ n)
    (t : Ideal.map (Ideal.Quotient.mk (J^(n+1))) (J^n)) :
    wittCoordinateAuxiliaryDivided p k n hn (submoduleSupAddition _ _ _ _ (0,t)) = 0 := by
  rw [wittCoordinateAuxiliaryDivided_add,map_zero]

end VasiuICM

import RequestProject.Reuse.WittCoordinateQuotientFrame

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "J" => Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → S))
local instance sourceDomain : IsDomain S := wittFinTwo_isDomain p k

def wittCoordinateQuotientIdealElement (n : ℕ) (z : Ideal.span {E}) :
    Ideal.span {Ideal.Quotient.mk (J^n) E} :=
  wittCoordinateQuotientRelationCoordinate p k n
    (Ideal.Quotient.mk (J^n) ((principalIdealCoordinateEquiv S E (wittFinTwoRelation_ne_zero p k)).symm z))

theorem wittCoordinateQuotientIdealElement_coe (n : ℕ) (z : Ideal.span {E}) :
    (wittCoordinateQuotientIdealElement p k n z : S ⧸ J^n) = Ideal.Quotient.mk (J^n) (z : S) := by
  change Ideal.Quotient.mk (J^n) _ * Ideal.Quotient.mk (J^n) E = _
  rw [← map_mul,principalIdealCoordinateEquiv_symm_mul]

theorem wittCoordinateQuotientFrame_projection_divided (n : ℕ) (z : Ideal.span {E}) :
    (wittCoordinateQuotientFrameData p k n).divided (wittCoordinateQuotientIdealElement p k n z) =
      Ideal.Quotient.mk (J^n) (wittFinTwoDividedFrobenius p k z) := by
  change regularPrincipalDividedFrobenius (S ⧸ J^n) _ _ _
    (regularPrincipalIdealCoordinateEquiv (S ⧸ J^n) _ _ _) = _
  rw [regularPrincipalDividedFrobenius_coordinate,wittCoordinateQuotientFrobenius_mk]
  rfl

theorem wittCoordinateQuotientFrame_projection_frobenius (n : ℕ) :
    (wittCoordinateQuotientFrobenius p k n).comp (Ideal.Quotient.mk (J^n)) =
      (Ideal.Quotient.mk (J^n)).comp (wittPowerSeriesFrobenius 2 p k) := by
  ext f
  rfl

end VasiuICM

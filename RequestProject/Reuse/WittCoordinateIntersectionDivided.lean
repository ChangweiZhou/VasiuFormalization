import RequestProject.Reuse.WittCoordinateQuotientFrameProjection

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "J" => Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → S))
local instance coordinateIntersectionDomain : IsDomain S := wittFinTwo_isDomain p k

theorem wittCoordinateIntersection_coordinate_mem (n : ℕ) (z : Ideal.span {E})
    (hz : (z : S) ∈ J^n) :
    (principalIdealCoordinateEquiv S E (wittFinTwoRelation_ne_zero p k)).symm z ∈ J^n := by
  apply (wittCoordinateIdeal_relation_saturated p k n _).mp
  rw [mul_comm,principalIdealCoordinateEquiv_symm_mul]
  exact hz

theorem wittCoordinateIntersection_divided_mem (n : ℕ) (z : Ideal.span {E})
    (hz : (z : S) ∈ J^n) :
    wittFinTwoDividedFrobenius p k z ∈ J^(p*n) := by
  exact wittCoordinateIdeal_frobenius_mem p k n _
    (wittCoordinateIntersection_coordinate_mem p k n z hz)

theorem wittCoordinateIntersection_divided_zero (n : ℕ) (hn : 1 ≤ n)
    (z : Ideal.span {E}) (hz : (z : S) ∈ J^n) :
    Ideal.Quotient.mk (J^(n+1)) (wittFinTwoDividedFrobenius p k z) = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  have hp : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have h : n+1 ≤ p*n := by nlinarith
  exact (Ideal.pow_le_pow_right h) (wittCoordinateIntersection_divided_mem p k n z hz)

end VasiuICM

import RequestProject.Reuse.PowerSeriesVariableIdealOrder
import RequestProject.Reuse.WittFinTwoDividedFrobenius
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "S" => MvPowerSeries (Fin 2) W
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "J" => Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → S))

theorem wittFinTwoRelation_order_zero : MvPowerSeries.order E = 0 := by
  by_contra h
  have hc := MvPowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mp h
  have hp : (p : W)=0 := by simpa only [map_sub,map_natCast,MvPowerSeries.constantCoeff_X,sub_zero] using! hc
  exact (WittVector.irreducible (k := k) p).ne_zero hp

theorem wittCoordinateIdeal_relation_saturated (n : ℕ) (f : S) :
    E*f ∈ J^n ↔ f ∈ J^n := by
  rw [powerSeries_mem_variableIdeal_pow_iff_order, powerSeries_mem_variableIdeal_pow_iff_order,
    MvPowerSeries.order_mul,wittFinTwoRelation_order_zero,zero_add]

end VasiuICM

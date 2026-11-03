import RequestProject.Reuse.WittPowerSeriesReduction
import Mathlib.RingTheory.MvPowerSeries.Expand

noncomputable section
namespace VasiuICM
open MvPowerSeries
variable (d p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p] [PerfectRing k p]
local notation "W" => MvPowerSeries (Fin d) (WittVector p k)

/-- Witt Frobenius on coefficients and T_i ↦ T_i^p on variables. -/
def wittPowerSeriesFrobenius : W →+* W :=
  (MvPowerSeries.map WittVector.frobenius).comp
    (MvPowerSeries.expand p (Fact.out : p.Prime).ne_zero).toRingHom

theorem wittPowerSeriesFrobenius_natCast (n : ℕ) :
    wittPowerSeriesFrobenius d p k (n : W) = (n : W) := map_natCast _ n

theorem wittPowerSeriesReduction_frobenius (a : W) :
    wittPowerSeriesReduction d p k (wittPowerSeriesFrobenius d p k a) =
      (wittPowerSeriesReduction d p k a) ^ p := by
  have hc : (WittVector.constantCoeff : WittVector p k →+* k).comp WittVector.frobenius =
      (frobenius k p).comp WittVector.constantCoeff := by
    ext x
    exact WittVector.coeff_frobenius_charP p x 0
  change MvPowerSeries.map WittVector.constantCoeff
    (MvPowerSeries.map WittVector.frobenius
      (MvPowerSeries.expand p (Fact.out : p.Prime).ne_zero a)) = _
  rw [map_map, hc, ← map_map, map_expand]
  exact map_frobenius_expand p (Fact.out : p.Prime).ne_zero

theorem wittPowerSeriesReduction_p :
    wittPowerSeriesReduction d p k (p : W) = 0 := by
  have h : (p : W) ∈ RingHom.ker (wittPowerSeriesReduction d p k) := by
    rw [wittPowerSeriesReduction_ker]
    exact Ideal.subset_span (Set.mem_singleton _)
  exact h

theorem wittPowerSeriesReduction_E (h : W) :
    wittPowerSeriesReduction d p k ((p : W) - h) = -wittPowerSeriesReduction d p k h := by
  rw [map_sub, wittPowerSeriesReduction_p, zero_sub]
end VasiuICM
#print axioms VasiuICM.wittPowerSeriesFrobenius
#print axioms VasiuICM.wittPowerSeriesFrobenius_natCast
#print axioms VasiuICM.wittPowerSeriesReduction_frobenius
#print axioms VasiuICM.wittPowerSeriesReduction_p
#print axioms VasiuICM.wittPowerSeriesReduction_E

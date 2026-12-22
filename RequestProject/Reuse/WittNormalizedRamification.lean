import RequestProject.Reuse.NormalizedRamificationOrder
import RequestProject.Reuse.WittPowerSeriesReduction

noncomputable section
namespace VasiuICM
open MvPowerSeries
variable (d p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p] [PerfectRing k p]
local notation "W" => MvPowerSeries (Fin d) (WittVector p k)

/-- Literal Witt-series specialization of the normalized relation/order bridge. -/
theorem wittNormalizedPresentation_reducedOrder_lt
    (A : Type*) [CommRing A] (h : W) (hzero : constantCoeff h = 0)
    (q : W →+* A) (hq : q ((p : W) - h) = 0)
    (m : Ideal A) (hX : ∀ i, q (X i) ∈ m) (n : ℕ)
    (hn : (p : A) ∉ m ^ n) :
    (wittPowerSeriesReduction d p k h).order < (n : ℕ∞) := by
  apply normalizedPresentation_reducedOrder_lt (Fin d) (WittVector p k) k A
    WittVector.constantCoeff (p : WittVector p k) WittVector.ker_constantCoeff
    h hzero q
  · simpa only [map_natCast] using! hq
  · exact hX
  · simpa only [map_natCast] using! hn

/-- The quotient is the actual W/(p−h); no presentation isomorphism is supplied. -/
theorem wittNormalizedQuotient_reducedOrder_lt
    (h : W) (hzero : constantCoeff h = 0)
    (m : Ideal (W ⧸ Ideal.span {(p : W) - h}))
    (hX : ∀ i, Ideal.Quotient.mk (Ideal.span {(p : W) - h}) (X i) ∈ m)
    (n : ℕ) (hn : (p : W ⧸ Ideal.span {(p : W) - h}) ∉ m ^ n) :
    (wittPowerSeriesReduction d p k h).order < (n : ℕ∞) := by
  apply wittNormalizedPresentation_reducedOrder_lt d p k
    (W ⧸ Ideal.span {(p : W) - h}) h hzero
    (Ideal.Quotient.mk (Ideal.span {(p : W) - h}))
  · exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  · exact hX
  · exact hn
end VasiuICM
#print axioms VasiuICM.wittNormalizedPresentation_reducedOrder_lt
#print axioms VasiuICM.wittNormalizedQuotient_reducedOrder_lt

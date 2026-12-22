import RequestProject.Reuse.PowerSeriesPrincipalReduction
import Mathlib.RingTheory.WittVector.Complete

noncomputable section
namespace VasiuICM
open MvPowerSeries
variable (d p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p] [PerfectRing k p]

/-- The literal coefficient reduction of W(k)[[T_1,...,T_d]]. -/
def wittPowerSeriesReduction :
    MvPowerSeries (Fin d) (WittVector p k) →+* MvPowerSeries (Fin d) k :=
  MvPowerSeries.map WittVector.constantCoeff

theorem wittPowerSeriesReduction_coeff (a : MvPowerSeries (Fin d) (WittVector p k))
    (n : Fin d →₀ ℕ) :
    coeff n (wittPowerSeriesReduction d p k a) = WittVector.constantCoeff (coeff n a) := rfl

theorem wittPowerSeriesReduction_surjective :
    Function.Surjective (wittPowerSeriesReduction d p k) :=
  powerSeriesMap_surjective (Fin d) (WittVector p k) k WittVector.constantCoeff
    (WittVector.constantCoeff_surjective p)

theorem wittPowerSeriesReduction_ker :
    RingHom.ker (wittPowerSeriesReduction d p k) =
      Ideal.span {(p : MvPowerSeries (Fin d) (WittVector p k))} := by
  simpa only [wittPowerSeriesReduction, map_natCast] using!
    powerSeriesMap_ker (Fin d) (WittVector p k) k WittVector.constantCoeff
      (p : WittVector p k) WittVector.ker_constantCoeff

def wittPowerSeriesQuotientPEquiv :
    (MvPowerSeries (Fin d) (WittVector p k) ⧸
      Ideal.span {(p : MvPowerSeries (Fin d) (WittVector p k))}) ≃+* MvPowerSeries (Fin d) k :=
  (Ideal.quotEquivOfEq (wittPowerSeriesReduction_ker d p k).symm).trans
    (RingHom.quotientKerEquivOfSurjective (wittPowerSeriesReduction_surjective d p k))

theorem wittPowerSeriesQuotientPEquiv_mk (a : MvPowerSeries (Fin d) (WittVector p k)) :
    wittPowerSeriesQuotientPEquiv d p k (Ideal.Quotient.mk _ a) =
      wittPowerSeriesReduction d p k a := rfl

theorem wittPowerSeriesReduction_ne_zero_iff (a : MvPowerSeries (Fin d) (WittVector p k)) :
    wittPowerSeriesReduction d p k a ≠ 0 ↔
      a ∉ Ideal.span {(p : MvPowerSeries (Fin d) (WittVector p k))} := by
  rw [← wittPowerSeriesReduction_ker]
  rfl
end VasiuICM
#print axioms VasiuICM.wittPowerSeriesReduction
#print axioms VasiuICM.wittPowerSeriesReduction_surjective
#print axioms VasiuICM.wittPowerSeriesReduction_ker
#print axioms VasiuICM.wittPowerSeriesQuotientPEquiv
#print axioms VasiuICM.wittPowerSeriesQuotientPEquiv_mk
#print axioms VasiuICM.wittPowerSeriesReduction_ne_zero_iff

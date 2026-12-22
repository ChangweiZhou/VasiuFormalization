import RequestProject.Reuse.PrincipalDividedFrobenius
import RequestProject.Reuse.WittPowerSeriesFrobeniusReduction
import RequestProject.Reuse.NYLLPowerSeriesComplete
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

noncomputable section
namespace VasiuICM
open IsLocalRing
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "σ" => wittPowerSeriesFrobenius 2 p k

theorem wittFinTwo_isDomain : IsDomain S := NoZeroDivisors.to_isDomain S
local instance wittFinTwoDomain : IsDomain S := wittFinTwo_isDomain p k

theorem wittFinTwoRelation_ne_zero : E ≠ 0 := by
  intro h
  have hc := congrArg (MvPowerSeries.constantCoeff : S →+* WittVector p k) h
  have hp : (p : WittVector p k) = 0 := by
    simpa only [map_sub, map_natCast, MvPowerSeries.constantCoeff_X, sub_zero, map_zero] using! hc
  exact (WittVector.irreducible (k := k) p).ne_zero hp

def wittFinTwoDividedFrobenius : (Ideal.span {E}) →ₛₗ[σ] S :=
  principalDividedFrobenius S E (wittFinTwoRelation_ne_zero p k) σ

theorem wittFinTwoDividedFrobenius_coordinate (a : S) :
    wittFinTwoDividedFrobenius p k
      (principalIdealCoordinateEquiv S E (wittFinTwoRelation_ne_zero p k) a) = σ a :=
  principalDividedFrobenius_coordinate S E (wittFinTwoRelation_ne_zero p k) σ a

theorem wittFinTwoDividedFrobenius_generator :
    wittFinTwoDividedFrobenius p k (principalIdealGenerator S E) = 1 :=
  principalDividedFrobenius_generator S E (wittFinTwoRelation_ne_zero p k) σ

theorem wittFinTwoDividedFrobenius_relation (z : Ideal.span {E}) :
    σ (z : S) = σ E * wittFinTwoDividedFrobenius p k z :=
  principalDividedFrobenius_relation S E (wittFinTwoRelation_ne_zero p k) σ z

theorem wittFinTwoFrobenius_mod_p (a : S) :
    σ a - a ^ p ∈ Ideal.span {(p : S)} := by
  rw [← wittPowerSeriesReduction_ker 2 p k]
  change wittPowerSeriesReduction 2 p k (σ a - a ^ p) = 0
  rw [map_sub, wittPowerSeriesReduction_frobenius, map_pow, sub_self]

theorem wittFinTwoRelation_prime_le_maximal :
    Ideal.span {E} ⊔ Ideal.span {(p : S)} ≤ maximalIdeal S := by
  have hm : maximalIdeal S = (maximalIdeal (WittVector p k)).comap MvPowerSeries.constantCoeff :=
    AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.MvPowerSeries_isAdicComplete_maximalIdeal.M4cP4PS.maximalIdeal_eq_comap
  have hp : (p : WittVector p k) ∈ maximalIdeal (WittVector p k) := by
    rw [(WittVector.irreducible (k := k) p).maximalIdeal_eq]
    exact Ideal.subset_span (Set.mem_singleton _)
  apply sup_le
  · apply (maximalIdeal S).span_singleton_le_iff_mem.mpr
    rw [hm]
    change MvPowerSeries.constantCoeff E ∈ maximalIdeal (WittVector p k)
    simpa only [map_sub, map_natCast, MvPowerSeries.constantCoeff_X, sub_zero] using! hp
  · apply (maximalIdeal S).span_singleton_le_iff_mem.mpr
    rw [hm]
    change MvPowerSeries.constantCoeff (p : S) ∈ maximalIdeal (WittVector p k)
    simpa only [map_natCast] using! hp

theorem wittFinTwoRelation_prime_le_jacobson :
    Ideal.span {E} ⊔ Ideal.span {(p : S)} ≤ Ring.jacobson S := by
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
  exact wittFinTwoRelation_prime_le_maximal p k

end VasiuICM

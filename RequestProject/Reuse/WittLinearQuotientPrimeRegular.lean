import RequestProject.Reuse.FinTwoLinearQuotient
import RequestProject.Reuse.WittFinTwoCanonicalDelta

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}

theorem wittLinearQuotient_prime_regular : IsRegular (p : Q) := by
  have hp : (p : PowerSeries (WittVector p k)) ≠ 0 := by
    intro h
    have hc := congrArg (PowerSeries.constantCoeff : PowerSeries (WittVector p k) →+* WittVector p k) h
    exact (WittVector.irreducible (k := k) p).ne_zero (by simpa only [map_natCast, map_zero] using! hc)
  let e := finTwoLinearQuotientEquiv p k
  constructor
  · intro a b h
    apply e.injective
    apply mul_left_cancel₀ hp
    simpa only [map_mul, map_natCast] using! congrArg e h
  · intro a b h
    apply e.injective
    apply mul_right_cancel₀ hp
    simpa only [map_mul, map_natCast] using! congrArg e h

theorem wittLinearQuotient_one_sub_prime_pow_unit (n : ℕ) (hn : n ≠ 0) :
    IsUnit (1 - (p : Q)^n) := by
  have hu : IsUnit (1 - (p : WittVector p k)^n) := by
    apply WittVector.isUnit_of_coeff_zero_ne_zero
    change WittVector.constantCoeff (1 - (p : WittVector p k)^n) ≠ 0
    simp only [map_sub, map_one, map_pow, map_natCast, CharP.cast_eq_zero,
      zero_pow hn, sub_zero, ne_eq, one_ne_zero, not_false_eq_true]
  have hm := (hu.map (MvPowerSeries.C : WittVector p k →+* S)).map
    (Ideal.Quotient.mk (Ideal.span {E}))
  simpa only [map_sub, map_one, map_pow, map_natCast] using! hm

end VasiuICM

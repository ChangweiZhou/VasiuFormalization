import RequestProject.Reuse.FinTwoLinearQuotient

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "A" => PowerSeries W
local notation "S" => MvPowerSeries (Fin 2) W
local notation "T" => PowerSeries A
local instance finTwoReadbackOuterCoefficientAlgebra : Algebra A T := MvPowerSeries.instAlgebra

theorem finTwoLinearQuotientEquiv_mk (z : S) :
    finTwoLinearQuotientEquiv p k (Ideal.Quotient.mk _ z) =
      wittIteratedLinearQuotientEquiv p k (Ideal.Quotient.mk _ (finTwoSeriesEquiv z)) := rfl

theorem finTwoLinearQuotientEquiv_C (a : W) :
    finTwoLinearQuotientEquiv p k (Ideal.Quotient.mk _ (MvPowerSeries.C a)) = PowerSeries.C a := by
  rw [finTwoLinearQuotientEquiv_mk, finTwoSeriesEquiv_C]
  simpa only [Polynomial.coe_C, Polynomial.coe_X, Polynomial.eval_C, Polynomial.eval_X] using!
    wittIteratedLinearQuotientEquiv_polynomial p k (Polynomial.C (PowerSeries.C a))

theorem finTwoLinearQuotientEquiv_X_zero :
    finTwoLinearQuotientEquiv p k (Ideal.Quotient.mk _ (MvPowerSeries.X (0 : Fin 2))) = (p : A) := by
  rw [finTwoLinearQuotientEquiv_mk, finTwoSeriesEquiv_X_zero]
  simpa only [Polynomial.coe_C, Polynomial.coe_X, Polynomial.eval_C, Polynomial.eval_X] using!
    wittIteratedLinearQuotientEquiv_polynomial p k Polynomial.X

theorem finTwoLinearQuotientEquiv_X_one :
    finTwoLinearQuotientEquiv p k (Ideal.Quotient.mk _ (MvPowerSeries.X (1 : Fin 2))) = PowerSeries.X := by
  rw [finTwoLinearQuotientEquiv_mk, finTwoSeriesEquiv_X_one]
  simpa only [Polynomial.coe_C, Polynomial.coe_X, Polynomial.eval_C, Polynomial.eval_X] using!
    wittIteratedLinearQuotientEquiv_polynomial p k (Polynomial.C PowerSeries.X)

end VasiuICM

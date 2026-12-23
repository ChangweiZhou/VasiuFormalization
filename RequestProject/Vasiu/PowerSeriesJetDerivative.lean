import RequestProject.Vasiu.PolynomialJetDerivation
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Algebra.Polynomial.Div

/-! Literal finite Taylor truncation is an algebra map into the polynomial jet.
Its derivative uses ONE extra jet, by the native exact truncation identity.
No algebraic differential module of the power-series ring is identified. -/
noncomputable section
namespace VasiuICM.PolynomialJet
variable (K : Type*) [CommRing K]

theorem quotient_trunc_polynomial (N : ℕ) (p : Polynomial K) :
    Ideal.Quotient.mk (xPowerIdeal K N) (PowerSeries.trunc N (p : PowerSeries K)) =
      Ideal.Quotient.mk (xPowerIdeal K N) p := by
  apply Ideal.Quotient.eq.mpr
  apply Ideal.mem_span_singleton.mpr
  apply Polynomial.X_pow_dvd_iff.mpr
  intro i hi
  simp only [Polynomial.coeff_sub, PowerSeries.coeff_trunc, if_pos hi,
    Polynomial.coeff_coe, sub_self]

theorem quotient_trunc_mul (N : ℕ) (f g : PowerSeries K) :
    Ideal.Quotient.mk (xPowerIdeal K N) (PowerSeries.trunc N (f * g)) =
      Ideal.Quotient.mk (xPowerIdeal K N) (PowerSeries.trunc N f) *
        Ideal.Quotient.mk (xPowerIdeal K N) (PowerSeries.trunc N g) := by
  rw [← map_mul]
  have ht : PowerSeries.trunc N (f * g) =
      PowerSeries.trunc N
        (((PowerSeries.trunc N f * PowerSeries.trunc N g) : Polynomial K) :
          PowerSeries K) := by
    simpa only [Polynomial.coe_mul] using!
      (PowerSeries.trunc_trunc_mul_trunc (n := N) f g).symm
  rw [ht]
  exact quotient_trunc_polynomial K N
    (PowerSeries.trunc N f * PowerSeries.trunc N g)

theorem quotient_trunc_one (N : ℕ) :
    Ideal.Quotient.mk (xPowerIdeal K N) (PowerSeries.trunc N (1 : PowerSeries K)) = 1 := by
  simpa only [Polynomial.coe_one, map_one] using!
    quotient_trunc_polynomial K N (1 : Polynomial K)

theorem quotient_trunc_C (N : ℕ) (k : K) :
    Ideal.Quotient.mk (xPowerIdeal K N) (PowerSeries.trunc N (PowerSeries.C k)) =
      Ideal.Quotient.mk (xPowerIdeal K N) (Polynomial.C k) := by
  simpa only [Polynomial.coe_C] using!
    quotient_trunc_polynomial K N (Polynomial.C k)

def powerSeriesJet (N : ℕ) :
    PowerSeries K →ₐ[K] (Polynomial K ⧸ xPowerIdeal K N) where
  toFun f := Ideal.Quotient.mk (xPowerIdeal K N) (PowerSeries.trunc N f)
  map_zero' := by simp only [map_zero]
  map_one' := quotient_trunc_one K N
  map_add' f g := by simp only [map_add]
  map_mul' := quotient_trunc_mul K N
  commutes' k := quotient_trunc_C K N k

@[simp] theorem powerSeriesJet_apply (N : ℕ) (f : PowerSeries K) :
    powerSeriesJet K N f =
      Ideal.Quotient.mk (xPowerIdeal K N) (PowerSeries.trunc N f) := rfl

theorem jetReduction_powerSeriesJet (N : ℕ) (f : PowerSeries K) :
    jetReduction K N (powerSeriesJet K (N + 1) f) = powerSeriesJet K N f := by
  change Ideal.Quotient.mk (xPowerIdeal K N) (PowerSeries.trunc (N + 1) f) =
    Ideal.Quotient.mk (xPowerIdeal K N) (PowerSeries.trunc N f)
  calc
    _ = Ideal.Quotient.mk (xPowerIdeal K N)
        (PowerSeries.trunc N ((PowerSeries.trunc (N + 1) f : Polynomial K) :
          PowerSeries K)) := (quotient_trunc_polynomial K N _).symm
    _ = _ := by rw [PowerSeries.trunc_trunc_of_le f (Nat.le_succ N)]

theorem jetDerivative_powerSeriesJet (N : ℕ) (f : PowerSeries K) :
    letI := (jetReduction K N).toRingHom.toAlgebra
    jetDerivative K N (powerSeriesJet K (N + 1) f) =
      powerSeriesJet K N ((PowerSeries.derivative (R := K)) f) := by
  letI := (jetReduction K N).toRingHom.toAlgebra
  change Ideal.Quotient.mk (xPowerIdeal K N)
      (Polynomial.derivative (PowerSeries.trunc (N + 1) f)) =
    Ideal.Quotient.mk (xPowerIdeal K N)
      (PowerSeries.trunc N ((PowerSeries.derivative (R := K)) f))
  rw [PowerSeries.trunc_derivative]

end VasiuICM.PolynomialJet
#print axioms VasiuICM.PolynomialJet.powerSeriesJet
#print axioms VasiuICM.PolynomialJet.jetReduction_powerSeriesJet
#print axioms VasiuICM.PolynomialJet.jetDerivative_powerSeriesJet

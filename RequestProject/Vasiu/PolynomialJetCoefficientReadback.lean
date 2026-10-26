import RequestProject.Vasiu.PowerSeriesJetDerivative

/-! Coefficient readback from a genuine polynomial-jet equality. Positive pole
orders are handled by an explicit strict coefficient bound, not by silently
identifying a quotient with a polynomial ring. -/
noncomputable section
namespace VasiuICM.PolynomialJet

theorem polynomial_coeff_eq_of_jet_eq
    (K : Type*) [CommRing K] (N i : ℕ) (hi : i < N)
    (p : Polynomial K) (f : PowerSeries K)
    (h : Ideal.Quotient.mk (xPowerIdeal K N) p = powerSeriesJet K N f) :
    p.coeff i = PowerSeries.coeff i f := by
  change Ideal.Quotient.mk (xPowerIdeal K N) p =
    Ideal.Quotient.mk (xPowerIdeal K N) (PowerSeries.trunc N f) at h
  have hd : (Polynomial.X : Polynomial K)^N ∣ p - PowerSeries.trunc N f :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h)
  have hc := Polynomial.X_pow_dvd_iff.mp hd i hi
  simpa only [Polynomial.coeff_sub, PowerSeries.coeff_trunc, if_pos hi,
    sub_eq_zero] using hc

end VasiuICM.PolynomialJet
#print axioms VasiuICM.PolynomialJet.polynomial_coeff_eq_of_jet_eq

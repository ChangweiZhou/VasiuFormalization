import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction

/-! A nonzero cube has a native discrete valuation whose integer exponent is
three times an integer. This is a one-step valuation statement, not a claim
about arbitrary 3-power torsion or good reduction. -/
namespace VasiuICM
open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum
variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

theorem nativeDVR_cube_valuation_exponent {d z : K} (hd : d ≠ 0) (hz : d = z ^ 3) :
    ∃ m : ℤ, valuation K (maximalIdeal R) d =
      (↑(Multiplicative.ofAdd (3 * m)) : WithZero (Multiplicative ℤ)) := by
  let v := valuation K (maximalIdeal R)
  have hzn : z ≠ 0 := by intro h; simp [h] at hz; exact hd hz
  have hv : v z ≠ 0 := by simpa using! hzn
  refine ⟨Multiplicative.toAdd ((v z).unzero hv), ?_⟩
  rw [hz, map_pow]
  rw [show (3 : ℤ) * Multiplicative.toAdd ((v z).unzero hv) =
      (3 : ℕ) • Multiplicative.toAdd ((v z).unzero hv) by simp [nsmul_eq_mul]]
  rw [ofAdd_nsmul]
  simp only [ofAdd_toAdd, WithZero.coe_pow, WithZero.coe_unzero]
  rfl

end VasiuICM
#print axioms VasiuICM.nativeDVR_cube_valuation_exponent

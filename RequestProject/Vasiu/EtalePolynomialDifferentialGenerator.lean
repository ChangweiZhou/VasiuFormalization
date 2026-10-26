import RequestProject.Vasiu.EtalePolynomialDifferentialCoefficient

noncomputable section
universe u v
namespace VasiuICM
variable (K : Type u) (B : Type v)
  [CommRing K] [CommRing B] [Algebra K B] [Algebra (Polynomial K) B]
  [IsScalarTower K (Polynomial K) B] [Algebra.FormallyEtale (Polynomial K) B]

/-- Every actual differential is its constructed coefficient times the
literal polynomial differential, not a supplied frame. -/
theorem etalePolynomialDifferential_eq_coefficient_smul (ω : Ω[B⁄K]) :
    ω = etalePolynomialDifferentialEquiv K B ω •
      KaehlerDifferential.D K B (algebraMap (Polynomial K) B Polynomial.X) := by
  apply (etalePolynomialDifferentialEquiv K B).injective
  rw [map_smul, etalePolynomialDifferentialEquiv_D_X, smul_eq_mul, mul_one]

end VasiuICM
#print axioms VasiuICM.etalePolynomialDifferential_eq_coefficient_smul

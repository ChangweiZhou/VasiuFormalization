import RequestProject.Vasiu.PolynomialCoordinateAwayGeneration
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-! Exact coordinate-basic-open preimages for the actual polynomial
projective standard charts, with the same normalized Away ratios. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ : Type v} {R : Type u} [CommRing R]

theorem polynomialCoordinateChart_preimage_basicOpen (j i : σ) :
    Proj.awayι (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X j)
      (MvPolynomial.isHomogeneous_X R j) (by decide : 0 < (1 : ℕ)) ⁻¹ᵁ
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i) =
      PrimeSpectrum.basicOpen (polynomialCoordinateAwayRatio (R := R) j i) := by
  rw [Proj.awayι_preimage_basicOpen _ (MvPolynomial.isHomogeneous_X R j)
    (by decide : 0 < (1 : ℕ)) (MvPolynomial.isHomogeneous_X R i)
    (by decide : 0 < (1 : ℕ))]
  congr 1
  simp only [polynomialCoordinateAwayRatio,Away.isLocalizationElem,pow_one]

end VasiuICM
#print axioms VasiuICM.polynomialCoordinateChart_preimage_basicOpen

import RequestProject.Vasiu.PolynomialSegreProductChartCover
import RequestProject.Vasiu.PolynomialCoordinateChartPreimage

/-! The exact inverse image of one actual product chart in another is the
principal open of the literal normalized tensor coordinate. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomogeneousLocalization
open scoped TensorProduct
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra segreCoordinateChartAlgebra
variable {R : Type u} [CommRing R] {σ τ : Type}

theorem polynomialSegreProductChart_preimage_chart (i a : σ) (j b : τ) :
    polynomialSegreProductChart (R := R) i j ⁻¹ᵁ
      (polynomialSegreProductChart (R := R) a b).opensRange =
        PrimeSpectrum.basicOpen (polynomialSegreChartCoordinate (R := R) i j (a,b)) := by
  rw [polynomialSegreProductChart_opensRange,Scheme.Hom.preimage_inf,
    ← Scheme.Hom.comp_preimage,← Scheme.Hom.comp_preimage,
    polynomialSegreProductChart_fst,polynomialSegreProductChart_snd]
  rw [Scheme.Hom.comp_preimage,Scheme.Hom.comp_preimage]
  simp only [polynomialCoordinateChartInclusion,polynomialCoordinateChart_preimage_basicOpen]
  change PrimeSpectrum.basicOpen
      (polynomialCoordinateAwayRatio (R := R) i a ⊗ₜ[R]
        (1 : Away (MvPolynomial.homogeneousSubmodule τ R) (MvPolynomial.X j))) ⊓
    PrimeSpectrum.basicOpen
      ((1 : Away (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i)) ⊗ₜ[R]
        polynomialCoordinateAwayRatio (R := R) j b) = _
  rw [← PrimeSpectrum.basicOpen_mul]
  congr 1
  change (polynomialCoordinateAwayRatio (R := R) i a ⊗ₜ[R] (1 :
      Away (MvPolynomial.homogeneousSubmodule τ R) (MvPolynomial.X j))) *
      ((1 : Away (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i)) ⊗ₜ[R]
        polynomialCoordinateAwayRatio (R := R) j b) = _
  simp only [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul,polynomialSegreChartCoordinate]

end VasiuICM
#print axioms VasiuICM.polynomialSegreProductChart_preimage_chart

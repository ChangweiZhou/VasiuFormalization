import RequestProject.Vasiu.HomogeneousPolynomialChartFractions
import RequestProject.Vasiu.GeneralHomogeneousCoordinateAwayPolynomialEval
import Mathlib.RingTheory.Ideal.Quotient.Operations

noncomputable section
universe u
open HomogeneousLocalization
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R σ : Type u} [CommRing R]

abbrev PolynomialQuotientChartLocalization (I : Ideal (MvPolynomial σ R)) (i : σ) :=
  Localization.Away (Ideal.Quotient.mk I (MvPolynomial.X i))

def polynomialToQuotientChartLocalization (I : Ideal (MvPolynomial σ R)) (i : σ) :
    MvPolynomial σ R →+* PolynomialQuotientChartLocalization I i :=
  (algebraMap (MvPolynomial σ R ⧸ I) _).comp (Ideal.Quotient.mk I)

def homogeneousQuotientLocalizedChartMap (I : Ideal (MvPolynomial σ R)) (i : σ) :
    Away (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i) →+*
      PolynomialQuotientChartLocalization I i :=
  generalHomogeneousCoordinateAwayEvaluation
    ((polynomialToQuotientChartLocalization I i).comp MvPolynomial.C)
    (fun j => polynomialToQuotientChartLocalization I i (MvPolynomial.X j)) i
    (IsLocalization.Away.algebraMap_isUnit (Ideal.Quotient.mk I (MvPolynomial.X i)))

theorem homogeneousQuotientLocalizedChartMap_denominator
    (I : Ideal (MvPolynomial σ R)) (i : σ) (n : ℕ)
    (F : MvPolynomial σ R) (hF : F.IsHomogeneous n) :
    (polynomialToQuotientChartLocalization I i (MvPolynomial.X i))^n *
      homogeneousQuotientLocalizedChartMap I i (homogeneousPolynomialChartElement n F hF i) =
        polynomialToQuotientChartLocalization I i F := by
  have heval : MvPolynomial.eval₂Hom
      ((polynomialToQuotientChartLocalization I i).comp MvPolynomial.C)
      (fun j => polynomialToQuotientChartLocalization I i (MvPolynomial.X j)) =
        polynomialToQuotientChartLocalization I i := by
    ext <;> simp
  exact (generalHomogeneousCoordinateAwayEvaluation_mk_spec
    ((polynomialToQuotientChartLocalization I i).comp MvPolynomial.C)
    (fun j => polynomialToQuotientChartLocalization I i (MvPolynomial.X j)) i
    (IsLocalization.Away.algebraMap_isUnit (Ideal.Quotient.mk I (MvPolynomial.X i)))
    n F (by simpa using! hF)).trans (DFunLike.congr_fun heval F)

/-- Literal zero in the localized polynomial quotient is exactly a power
of the inverted coordinate times the homogeneous numerator lying in I. -/
theorem homogeneousQuotientLocalizedChartMap_eq_zero_iff
    (I : Ideal (MvPolynomial σ R)) (i : σ) (n : ℕ)
    (F : MvPolynomial σ R) (hF : F.IsHomogeneous n) :
    homogeneousQuotientLocalizedChartMap I i (homogeneousPolynomialChartElement n F hF i) = 0 ↔
      ∃ N : ℕ, (MvPolynomial.X i)^N * F ∈ I := by
  have hu : IsUnit (polynomialToQuotientChartLocalization I i (MvPolynomial.X i)) :=
    IsLocalization.Away.algebraMap_isUnit (Ideal.Quotient.mk I (MvPolynomial.X i))
  have hz : homogeneousQuotientLocalizedChartMap I i
      (homogeneousPolynomialChartElement n F hF i) = 0 ↔
        polynomialToQuotientChartLocalization I i F = 0 := by
    constructor
    · intro h
      rw [← homogeneousQuotientLocalizedChartMap_denominator I i n F hF,h,mul_zero]
    · intro h
      apply (hu.pow n).mul_left_cancel
      rw [mul_zero,homogeneousQuotientLocalizedChartMap_denominator,h]
  rw [hz]
  change algebraMap (MvPolynomial σ R ⧸ I) (PolynomialQuotientChartLocalization I i)
      (Ideal.Quotient.mk I F) = 0 ↔ _
  rw [IsLocalization.map_eq_zero_iff (Submonoid.powers (Ideal.Quotient.mk I (MvPolynomial.X i)))]
  constructor
  · rintro ⟨s,hs⟩
    obtain ⟨N,hN⟩ := s.property
    refine ⟨N,?_⟩
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simpa only [map_mul,map_pow,hN] using! hs
  · rintro ⟨N,hN⟩
    refine ⟨⟨(Ideal.Quotient.mk I (MvPolynomial.X i))^N,⟨N,rfl⟩⟩,?_⟩
    simpa only [map_mul,map_pow] using! Ideal.Quotient.eq_zero_iff_mem.mpr hN

end VasiuICM
#print axioms VasiuICM.homogeneousQuotientLocalizedChartMap_denominator
#print axioms VasiuICM.homogeneousQuotientLocalizedChartMap_eq_zero_iff

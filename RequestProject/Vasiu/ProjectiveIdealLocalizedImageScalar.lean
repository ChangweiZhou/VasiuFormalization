import RequestProject.Vasiu.ProjectiveIdealActualLocalizedQuotient
import RequestProject.Vasiu.PolynomialProjectiveChartScalar

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R σ : Type u} [CommRing R]

/-- Constants in the actual degree-zero image are the literal constants of
the localized polynomial quotient. -/
theorem homogeneousQuotientLocalizedChartMap_constants
    (J : Ideal (MvPolynomial σ R)) (i : σ) (r : R) :
    homogeneousQuotientLocalizedChartMap J i (generalHomogeneousCoordinateAwayConstants (R := R) i r) =
      polynomialToQuotientChartLocalization J i (MvPolynomial.C r) := by
  have h := homogeneousQuotientLocalizedChartMap_denominator J i 0 (MvPolynomial.C r)
    (MvPolynomial.isHomogeneous_C σ r)
  change homogeneousQuotientLocalizedChartMap J i
    (homogeneousPolynomialChartElement 0 (MvPolynomial.C r)
      (MvPolynomial.isHomogeneous_C σ r) i) = _
  simpa only [pow_zero,one_mul] using! h

/-- This action is defined directly from the original localization map,
not by transporting an action through a chosen section equivalence. -/
def homogeneousQuotientLocalizedImageConstants (J : Ideal (MvPolynomial σ R)) (i : σ) :
    R →+* (homogeneousQuotientLocalizedChartMap J i).range :=
  (homogeneousQuotientLocalizedChartMap J i).rangeRestrict.comp
    (generalHomogeneousCoordinateAwayConstants (R := R) i)

/-- Every actual section/image comparison having its literal section
readback preserves the ORIGINAL structural sectionsAlgebra. -/
theorem projectiveIdealLocalizedImage_scalar_readback
    (I : (Proj (MvPolynomial.homogeneousSubmodule σ R)).IdealSheafData)
    (J : Ideal (MvPolynomial σ R)) (i : σ)
    (E : Γ(I.subscheme,I.subschemeι ⁻¹ᵁ Proj.basicOpen
        (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i)) ≃+*
      (homogeneousQuotientLocalizedChartMap J i).range)
    (hE : ∀ z, (E (projectiveIdealChartSectionMap (MvPolynomial.homogeneousSubmodule σ R) I
      (MvPolynomial.X i) (MvPolynomial.isHomogeneous_X R i) one_pos z) :
        PolynomialQuotientChartLocalization J i) = homogeneousQuotientLocalizedChartMap J i z) :
    letI := (I.subschemeι ≫ polynomialProjectiveSpaceToSpec σ R).sectionsAlgebra
      (I.subschemeι ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i))
    ∀ r : R, (E (algebraMap R _ r) : PolynomialQuotientChartLocalization J i) =
      polynomialToQuotientChartLocalization J i (MvPolynomial.C r) := by
  letI := (I.subschemeι ≫ polynomialProjectiveSpaceToSpec σ R).sectionsAlgebra
    (I.subschemeι ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i))
  intro r
  have hs := projectiveIdealChartSectionMap_constant_structure σ R I i r
  change projectiveIdealChartSectionMap _ I _ _ _
      (generalHomogeneousCoordinateAwayConstants (R := R) i r) = algebraMap R _ r at hs
  rw [← hs,hE,homogeneousQuotientLocalizedChartMap_constants]

/-- The ring comparison upgrades to an R-algebra comparison with independently
defined, literal structural actions on both sides. -/
def projectiveIdealLocalizedImageAlgEquiv
    (I : (Proj (MvPolynomial.homogeneousSubmodule σ R)).IdealSheafData)
    (J : Ideal (MvPolynomial σ R)) (i : σ)
    (E : Γ(I.subscheme,I.subschemeι ⁻¹ᵁ Proj.basicOpen
        (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i)) ≃+*
      (homogeneousQuotientLocalizedChartMap J i).range)
    (hE : ∀ z, (E (projectiveIdealChartSectionMap (MvPolynomial.homogeneousSubmodule σ R) I
      (MvPolynomial.X i) (MvPolynomial.isHomogeneous_X R i) one_pos z) :
        PolynomialQuotientChartLocalization J i) = homogeneousQuotientLocalizedChartMap J i z) :
    letI := (I.subschemeι ≫ polynomialProjectiveSpaceToSpec σ R).sectionsAlgebra
      (I.subschemeι ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i))
    letI := (homogeneousQuotientLocalizedImageConstants J i).toAlgebra
    Γ(I.subscheme,I.subschemeι ⁻¹ᵁ Proj.basicOpen
        (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i)) ≃ₐ[R]
      (homogeneousQuotientLocalizedChartMap J i).range := by
  letI := (I.subschemeι ≫ polynomialProjectiveSpaceToSpec σ R).sectionsAlgebra
    (I.subschemeι ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i))
  letI := (homogeneousQuotientLocalizedImageConstants J i).toAlgebra
  refine (AlgEquiv.ofCommutes (E) (?_))
  intro r
  apply Subtype.ext
  change (E (algebraMap R _ r) : PolynomialQuotientChartLocalization J i) =
    homogeneousQuotientLocalizedChartMap J i (generalHomogeneousCoordinateAwayConstants (R := R) i r)
  rw [homogeneousQuotientLocalizedChartMap_constants]
  exact projectiveIdealLocalizedImage_scalar_readback I J i E hE r

end VasiuICM
#print axioms VasiuICM.homogeneousQuotientLocalizedChartMap_constants
#print axioms VasiuICM.projectiveIdealLocalizedImage_scalar_readback
#print axioms VasiuICM.projectiveIdealLocalizedImageAlgEquiv

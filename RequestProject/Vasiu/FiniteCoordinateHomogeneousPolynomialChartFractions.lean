import RequestProject.Vasiu.ProjectiveIdealChartRestriction
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.Ring

noncomputable section
universe u
open HomogeneousLocalization
namespace VasiuICM.FiniteCoordinate
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type u} [CommRing R] {ι : Type}

def homogeneousPolynomialChartElement (n : ℕ) (F : MvPolynomial ι R)
    (hF : F.IsHomogeneous n) (i : ι) :
    Away (MvPolynomial.homogeneousSubmodule ι R) (MvPolynomial.X i) :=
  Away.mk _ (MvPolynomial.isHomogeneous_X R i) n F (by simpa using! hF)

def polynomialChartOverlapLeft (i j : ι) :=
  awayMap (MvPolynomial.homogeneousSubmodule ι R) (MvPolynomial.isHomogeneous_X R j)
    (rfl : (MvPolynomial.X i : MvPolynomial ι R) * MvPolynomial.X j = _)

def polynomialChartOverlapRight (i j : ι) :=
  awayMap (MvPolynomial.homogeneousSubmodule ι R) (MvPolynomial.isHomogeneous_X R i)
    (mul_comm (MvPolynomial.X i : MvPolynomial ι R) (MvPolynomial.X j))

def polynomialChartRatio (i j : ι) :
    Away (MvPolynomial.homogeneousSubmodule ι R) (MvPolynomial.X i) :=
  Away.isLocalizationElem (MvPolynomial.isHomogeneous_X R i) (MvPolynomial.isHomogeneous_X R j)

theorem polynomialChartOverlapRatio_isUnit (i j : ι) :
    IsUnit (polynomialChartOverlapLeft (R := R) i j (polynomialChartRatio i j)) := by
  letI := (polynomialChartOverlapLeft (R := R) i j).toAlgebra
  letI : IsLocalization.Away (polynomialChartRatio (R := R) i j)
      (Away (MvPolynomial.homogeneousSubmodule ι R)
        ((MvPolynomial.X i : MvPolynomial ι R) * MvPolynomial.X j)) :=
    Away.isLocalization_mul (MvPolynomial.isHomogeneous_X R i)
      (MvPolynomial.isHomogeneous_X R j) rfl (by decide : (1 : ℕ) ≠ 0)
  exact IsLocalization.Away.algebraMap_isUnit (polynomialChartRatio i j)

theorem homogeneousPolynomialChartElement_overlap
    (n : ℕ) (F : MvPolynomial ι R) (hF : F.IsHomogeneous n) (i j : ι) :
    polynomialChartOverlapLeft (R := R) i j (homogeneousPolynomialChartElement n F hF i) =
      polynomialChartOverlapLeft (R := R) i j (polynomialChartRatio (R := R) i j)^n *
        polynomialChartOverlapRight (R := R) i j (homogeneousPolynomialChartElement n F hF j) := by
  apply HomogeneousLocalization.val_injective _
  simp only [polynomialChartOverlapLeft,polynomialChartOverlapRight,
    polynomialChartRatio,homogeneousPolynomialChartElement,Away.isLocalizationElem,
    awayMap_mk,val_mul,val_pow,Away.val_mk,Localization.mk_mul,Localization.mk_pow,pow_one]
  rw [Localization.mk_eq_mk_iff,Localization.r_iff_exists]
  refine ⟨1,?_⟩
  simp only [OneMemClass.coe_one,one_mul,Submonoid.coe_mul,SubmonoidClass.coe_pow]
  simp only [pow_add,mul_pow]
  ring

/-- Raising the numerator by Xi gives the literal chart-ratio multiplier
on chart j, without changing the represented section on chart i. -/
theorem homogeneousPolynomialChartElement_coordinate_mul
    (n N : ℕ) (F : MvPolynomial ι R) (hF : F.IsHomogeneous n) (i j : ι) :
    homogeneousPolynomialChartElement (N+n) ((MvPolynomial.X i)^N * F)
      ((MvPolynomial.isHomogeneous_X_pow i N).mul hF) j =
    (polynomialChartRatio (R := R) j i)^N * homogeneousPolynomialChartElement n F hF j := by
  apply HomogeneousLocalization.val_injective _
  simp only [polynomialChartRatio,homogeneousPolynomialChartElement,Away.isLocalizationElem,
    val_mul,val_pow,Away.val_mk,Localization.mk_mul,Localization.mk_pow,pow_one]
  rw [Localization.mk_eq_mk_iff,Localization.r_iff_exists]
  refine ⟨1,?_⟩
  simp only [OneMemClass.coe_one,one_mul,Submonoid.coe_mul,SubmonoidClass.coe_pow]
  simp only [pow_add]

end VasiuICM.FiniteCoordinate
#print axioms VasiuICM.FiniteCoordinate.homogeneousPolynomialChartElement_overlap
#print axioms VasiuICM.FiniteCoordinate.homogeneousPolynomialChartElement_coordinate_mul

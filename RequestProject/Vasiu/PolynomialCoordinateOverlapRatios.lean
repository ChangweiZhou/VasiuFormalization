import RequestProject.Vasiu.PolynomialCoordinateAwayEvaluation
import Mathlib.Tactic.Ring

/-! Literal normalized-coordinate transitions on actual polynomial Proj
chart overlaps, with their genuinely invertible transition factor. -/
noncomputable section
universe u v
open HomogeneousLocalization
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ : Type v} {R : Type u} [CommRing R]

def polynomialCoordinateOverlapLeft (i j : σ) :=
  awayMap (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.isHomogeneous_X R j)
    (rfl : (MvPolynomial.X i : MvPolynomial σ R) * MvPolynomial.X j = _)

def polynomialCoordinateOverlapRight (i j : σ) :=
  awayMap (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.isHomogeneous_X R i)
    (mul_comm (MvPolynomial.X i : MvPolynomial σ R) (MvPolynomial.X j))

theorem polynomialCoordinateOverlapRatio_isUnit (i j : σ) :
    IsUnit (polynomialCoordinateOverlapLeft (R := R) i j
      (polynomialCoordinateAwayRatio i j)) := by
  letI := (polynomialCoordinateOverlapLeft (R := R) i j).toAlgebra
  letI : IsLocalization.Away
      (Away.isLocalizationElem (𝒜 := MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.isHomogeneous_X R i) (MvPolynomial.isHomogeneous_X R j))
      (Away (MvPolynomial.homogeneousSubmodule σ R)
        ((MvPolynomial.X i : MvPolynomial σ R) * MvPolynomial.X j)) :=
    Away.isLocalization_mul (MvPolynomial.isHomogeneous_X R i)
      (MvPolynomial.isHomogeneous_X R j) rfl (by decide : (1:ℕ) ≠ 0)
  have h := IsLocalization.Away.algebraMap_isUnit
    (Away.isLocalizationElem (𝒜 := MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.isHomogeneous_X R i) (MvPolynomial.isHomogeneous_X R j))
    (S := Away (MvPolynomial.homogeneousSubmodule σ R)
      ((MvPolynomial.X i : MvPolynomial σ R) * MvPolynomial.X j))
  simpa only [Away.isLocalizationElem,pow_one,polynomialCoordinateAwayRatio] using! h

theorem polynomialCoordinateOverlapRatio_transition (i j k : σ) :
    polynomialCoordinateOverlapLeft (R := R) i j (polynomialCoordinateAwayRatio i k) =
      polynomialCoordinateOverlapLeft (R := R) i j (polynomialCoordinateAwayRatio i j) *
        polynomialCoordinateOverlapRight (R := R) i j (polynomialCoordinateAwayRatio j k) := by
  apply HomogeneousLocalization.val_injective _
  simp only [polynomialCoordinateOverlapLeft,polynomialCoordinateOverlapRight,
    polynomialCoordinateAwayRatio,awayMap_mk,val_mul,Away.val_mk,Localization.mk_mul,pow_one]
  rw [Localization.mk_eq_mk_iff,Localization.r_iff_exists]
  refine ⟨1,?_⟩
  simp only [OneMemClass.coe_one,one_mul,Submonoid.coe_mul,SubmonoidClass.coe_pow]
  ring

end VasiuICM
#print axioms VasiuICM.polynomialCoordinateOverlapRatio_isUnit
#print axioms VasiuICM.polynomialCoordinateOverlapRatio_transition

import RequestProject.Vasiu.WeierstrassCubicCoefficientMap
import RequestProject.Vasiu.WeierstrassCubicAffineBaseChange
import RequestProject.Vasiu.WeierstrassCubicYAffineBaseChange
import Mathlib.Tactic.FinCases

/-! # Coefficient naturality of the actual cubic dehomogenizations

Changing coefficients commutes with setting Z = 1 and with setting Y = 1.
Both identities use the actual homogeneous quotient and the existing affine
quotient coefficient maps over arbitrary commutative rings.
-/

noncomputable section

namespace VasiuICM.WeierstrassCubic

open MvPolynomial

universe u
variable {A B : Type u} [CommRing A] [CommRing B]
variable (W : WeierstrassCurve A) (f : A →+* B)

private theorem affineQuotientMap_constant (a : A) :
    affineQuotientMap W (Polynomial.C (Polynomial.C a)) =
      algebraMap A (AffineCoordinateRing W) a := by
  have h := (Ideal.Quotient.mkₐ A (affineIdeal W)).commutes a
  simpa only [Polynomial.algebraMap_apply, Algebra.algebraMap_self] using! h

private theorem dehomogenize_coefficient_quotient :
    (affineCoefficientMap W f).comp ((affineQuotientMap W).comp dehomogenize) =
      ((affineQuotientMap (W.map f)).comp dehomogenize).comp (MvPolynomial.map f) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, MvPolynomial.map_C, dehomogenize,
      MvPolynomial.eval₂Hom_C]
    rw [affineQuotientMap_constant, affineQuotientMap_constant]
    exact affineCoefficientMap_base W f a
  · intro i
    simp only [RingHom.comp_apply, MvPolynomial.map_X, dehomogenize,
      MvPolynomial.eval₂Hom_X']
    fin_cases i
    · exact affineCoefficientMap_X W f
    · exact affineCoefficientMap_Y W f
    · change affineCoefficientMap W f (affineQuotientMap W 1) =
        affineQuotientMap (W.map f) 1
      simp only [map_one]

/-- The actual Z-dehomogenization commutes with changing coefficients. -/
theorem dehomCubic_coefficient :
    (affineCoefficientMap W f).comp (dehomCubic W) =
      (dehomCubic (W.map f)).comp (coordinateCoefficientMap W f) := by
  apply RingHom.ext
  intro x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  change affineCoefficientMap W f (dehomCubic W (quotientMap W p)) =
    dehomCubic (W.map f) (coordinateCoefficientMap W f (quotientMap W p))
  rw [coordinateCoefficientMap_quotientMap, dehomCubic_quotientMap,
    dehomCubic_quotientMap]
  exact DFunLike.congr_fun (dehomogenize_coefficient_quotient W f) p

end VasiuICM.WeierstrassCubic

namespace VasiuICM.WeierstrassCubicYChart

open MvPolynomial WeierstrassCubic

universe u
variable {A B : Type u} [CommRing A] [CommRing B]
variable (W : WeierstrassCurve A) (f : A →+* B)

private theorem yQuotientMap_constant (a : A) :
    yQuotientMap W (Polynomial.C (Polynomial.C a)) =
      (algebraMap A (YAffineRing W) : A →+* YAffineRing W) a := by
  have h := (Ideal.Quotient.mkₐ A (yIdeal W)).commutes a
  simpa only [Polynomial.algebraMap_apply, Algebra.algebraMap_self] using! h

private theorem yDehomogenize_coefficient_quotient :
    (yAffineCoefficientMap W f).comp ((yQuotientMap W).comp yDehomogenize) =
      ((yQuotientMap (W.map f)).comp yDehomogenize).comp (MvPolynomial.map f) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, MvPolynomial.map_C, yDehomogenize,
      MvPolynomial.eval₂Hom_C]
    rw [yQuotientMap_constant, yQuotientMap_constant]
    exact yAffineCoefficientMap_base W f a
  · intro i
    simp only [RingHom.comp_apply, MvPolynomial.map_X, yDehomogenize,
      MvPolynomial.eval₂Hom_X']
    fin_cases i
    · exact yAffineCoefficientMap_U W f
    · change yAffineCoefficientMap W f (yQuotientMap W 1) =
        yQuotientMap (W.map f) 1
      simp only [map_one]
    · exact yAffineCoefficientMap_V W f

/-- The actual Y-dehomogenization commutes with changing coefficients. -/
theorem dehomYCubic_coefficient :
    (yAffineCoefficientMap W f).comp (dehomYCubic W) =
      (dehomYCubic (W.map f)).comp (coordinateCoefficientMap W f) := by
  apply RingHom.ext
  intro x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  change yAffineCoefficientMap W f (dehomYCubic W (quotientMap W p)) =
    dehomYCubic (W.map f) (coordinateCoefficientMap W f (quotientMap W p))
  rw [coordinateCoefficientMap_quotientMap, dehomYCubic_quotientMap,
    dehomYCubic_quotientMap]
  exact DFunLike.congr_fun (yDehomogenize_coefficient_quotient W f) p

end VasiuICM.WeierstrassCubicYChart

#print axioms VasiuICM.WeierstrassCubic.dehomCubic_coefficient
#print axioms VasiuICM.WeierstrassCubicYChart.dehomYCubic_coefficient

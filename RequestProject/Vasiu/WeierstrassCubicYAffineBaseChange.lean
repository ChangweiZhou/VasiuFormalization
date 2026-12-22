import RequestProject.Foundations.AdjoinRootCoefficientPushout
import RequestProject.Vasiu.StandardModularUniversalYChart
import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.Tactic.Algebraize

/-! # Coefficient base change for the actual Y-chart affine presentation

The maps below use the existing `YAffineRing`, defined by dehomogenizing the
full homogeneous Weierstrass equation at Y = 1. They work over arbitrary
commutative rings and retain all five Weierstrass coefficients. The quotient
map fixes U = X/Y and V = Z/Y. No monicity or smoothness hypothesis is used.

The final target is the coefficient pushout for that original quotient ring.
Transport to the homogeneous localization and projective gluing are separate.
-/

noncomputable section

namespace VasiuICM.WeierstrassCubicYChart

open CategoryTheory Limits Polynomial

-- Mathlib v4.31: the direct quotient `Semiring` instance does not unify with the one
-- through `CommRing` that `CommRingCat.ofHom` expects, so use only the `CommRing` path here.
attribute [-instance] Ideal.Quotient.semiring Ideal.Quotient.commSemiring

universe u
variable {A B : Type u} [CommRing A] [CommRing B]
variable (W : WeierstrassCurve A) (f : A →+* B)

/-- The full dehomogenized Y-chart equation respects the coefficient map. -/
@[simp] theorem map_yPolynomial :
    yPolynomial (W.map f) = (yPolynomial W).map (Polynomial.mapRingHom f) := by
  simp [yPolynomial, yDehomogenize, WeierstrassCurve.Projective.polynomial,
    WeierstrassCurve.map, Polynomial.coe_mapRingHom]

/-- The coefficient map on the original Y-chart affine quotient. -/
def yAffineCoefficientMap : YAffineRing W →+* YAffineRing (W.map f) :=
  AdjoinRoot.map (Polynomial.mapRingHom f) (yPolynomial W)
    (yPolynomial (W.map f)) (by rw [map_yPolynomial])

/-- The original base maps commute with the actual coefficient map. -/
@[simp] theorem yAffineCoefficientMap_base (a : A) :
    yAffineCoefficientMap W f ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a) =
      (algebraMap B (YAffineRing (W.map f)) : B →+* YAffineRing (W.map f)) (f a) := by
  change AdjoinRoot.map (Polynomial.mapRingHom f) (yPolynomial W)
      (yPolynomial (W.map f)) _
      (AdjoinRoot.of (yPolynomial W) (Polynomial.C a)) =
    AdjoinRoot.of (yPolynomial (W.map f)) (Polynomial.C (f a))
  rw [AdjoinRoot.map_of]
  simp only [Polynomial.coe_mapRingHom, Polynomial.map_C]

/-- Coefficient base change fixes the original coordinate U = X/Y. -/
@[simp] theorem yAffineCoefficientMap_U :
    yAffineCoefficientMap W f (affineU W) = affineU (W.map f) := by
  change AdjoinRoot.map (Polynomial.mapRingHom f) (yPolynomial W)
      (yPolynomial (W.map f)) _
      (AdjoinRoot.of (yPolynomial W) (Polynomial.X : Polynomial A)) =
    AdjoinRoot.of (yPolynomial (W.map f)) (Polynomial.X : Polynomial B)
  rw [AdjoinRoot.map_of]
  simp only [Polynomial.coe_mapRingHom, Polynomial.map_X]

/-- Coefficient base change fixes the original coordinate V = Z/Y. -/
@[simp] theorem yAffineCoefficientMap_V :
    yAffineCoefficientMap W f (affineV W) = affineV (W.map f) := by
  change AdjoinRoot.map (Polynomial.mapRingHom f) (yPolynomial W)
      (yPolynomial (W.map f)) _ (AdjoinRoot.root (yPolynomial W)) =
    AdjoinRoot.root (yPolynomial (W.map f))
  exact AdjoinRoot.map_root _ _ _ _

private theorem yPolynomialCoefficient_isPushout :
    IsPushout (CommRingCat.ofHom f)
      (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A))
      (CommRingCat.ofHom (Polynomial.C : B →+* Polynomial B))
      (CommRingCat.ofHom (Polynomial.mapRingHom f)) := by
  algebraize [f, Polynomial.mapRingHom f]
  exact CommRingCat.isPushout_of_isPushout A B (Polynomial A) (Polynomial B)

/-- The original Y-chart affine quotient is the coefficient pushout. -/
theorem yAffineCoefficient_isPushout :
    IsPushout (CommRingCat.ofHom f)
      (CommRingCat.ofHom ((algebraMap A (YAffineRing W) : A →+* YAffineRing W)))
      (CommRingCat.ofHom ((algebraMap B (YAffineRing (W.map f)) : B →+* YAffineRing (W.map f))))
      (CommRingCat.ofHom (yAffineCoefficientMap W f)) := by
  have hroot := AlgebraicBaseChange.adjoinRoot_coefficient_isPushout
    (Polynomial.mapRingHom f) (yPolynomial W) (yPolynomial (W.map f))
    (map_yPolynomial W f)
  exact (yPolynomialCoefficient_isPushout f).paste_vert hroot

end VasiuICM.WeierstrassCubicYChart

#print axioms VasiuICM.WeierstrassCubicYChart.map_yPolynomial
#print axioms VasiuICM.WeierstrassCubicYChart.yAffineCoefficientMap
#print axioms VasiuICM.WeierstrassCubicYChart.yAffineCoefficientMap_base
#print axioms VasiuICM.WeierstrassCubicYChart.yAffineCoefficientMap_U
#print axioms VasiuICM.WeierstrassCubicYChart.yAffineCoefficientMap_V
#print axioms VasiuICM.WeierstrassCubicYChart.yAffineCoefficient_isPushout

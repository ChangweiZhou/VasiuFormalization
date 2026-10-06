import RequestProject.Foundations.AdjoinRootCoefficientPushout
import RequestProject.Vasiu.WeierstrassCubicChartAlgebra
import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.Tactic.Algebraize

/-! # Actual affine coefficient base change for the Weierstrass cubic

The coefficient map fixes the two coordinate generators, and its square with
the original coefficient maps is a ring pushout over arbitrary commutative
rings. This is a chart-level result; the projective pullback is a later step.

-/

noncomputable section

namespace VasiuICM.WeierstrassCubic

open CategoryTheory Limits Polynomial

universe u
variable {A B : Type u} [CommRing A] [CommRing B]
variable (W : WeierstrassCurve A) (f : A →+* B)

/-- The actual affine quotient map induced by the coefficient map. -/
def affineCoefficientMap : AffineCoordinateRing W →+* AffineCoordinateRing (W.map f) :=
  AdjoinRoot.map (Polynomial.mapRingHom f) W.toAffine.polynomial
    (W.map f).toAffine.polynomial (by
      rw [WeierstrassCurve.Affine.map_polynomial])

/-- The original coefficient maps commute with the actual quotient map. -/
@[simp] theorem affineCoefficientMap_base (a : A) :
    affineCoefficientMap W f (algebraMap A (AffineCoordinateRing W) a) =
      algebraMap B (AffineCoordinateRing (W.map f)) (f a) := by
  change AdjoinRoot.map (Polynomial.mapRingHom f) W.toAffine.polynomial
      (W.map f).toAffine.polynomial _
      (AdjoinRoot.of W.toAffine.polynomial (Polynomial.C a)) =
    AdjoinRoot.of (W.map f).toAffine.polynomial (Polynomial.C (f a))
  rw [AdjoinRoot.map_of]
  simp only [Polynomial.coe_mapRingHom, Polynomial.map_C]

/-- Coefficient base change fixes the actual X coordinate. -/
@[simp] theorem affineCoefficientMap_X :
    affineCoefficientMap W f (affineX W) = affineX (W.map f) := by
  change AdjoinRoot.map (Polynomial.mapRingHom f) W.toAffine.polynomial
      (W.map f).toAffine.polynomial _
      (AdjoinRoot.of W.toAffine.polynomial (Polynomial.X : Polynomial A)) =
    AdjoinRoot.of (W.map f).toAffine.polynomial (Polynomial.X : Polynomial B)
  rw [AdjoinRoot.map_of]
  simp only [Polynomial.coe_mapRingHom, Polynomial.map_X]

/-- Coefficient base change fixes the actual Y coordinate. -/
@[simp] theorem affineCoefficientMap_Y :
    affineCoefficientMap W f (affineY W) = affineY (W.map f) := by
  change AdjoinRoot.map (Polynomial.mapRingHom f) W.toAffine.polynomial
      (W.map f).toAffine.polynomial _ (AdjoinRoot.root W.toAffine.polynomial) =
    AdjoinRoot.root (W.map f).toAffine.polynomial
  exact AdjoinRoot.map_root _ _ _ _

private theorem polynomialCoefficient_isPushout :
    IsPushout (CommRingCat.ofHom f)
      (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A))
      (CommRingCat.ofHom (Polynomial.C : B →+* Polynomial B))
      (CommRingCat.ofHom (Polynomial.mapRingHom f)) := by
  algebraize [f, Polynomial.mapRingHom f]
  exact CommRingCat.isPushout_of_isPushout A B (Polynomial A) (Polynomial B)

/-- The actual affine cubic quotient, with its actual coefficient map, is the pushout. -/
theorem affineCoefficient_isPushout :
    IsPushout (CommRingCat.ofHom f)
      (CommRingCat.ofHom (algebraMap A (AffineCoordinateRing W)))
      (CommRingCat.ofHom (algebraMap B (AffineCoordinateRing (W.map f))))
      (CommRingCat.ofHom (affineCoefficientMap W f)) := by
  have hroot := AlgebraicBaseChange.adjoinRoot_coefficient_isPushout
    (Polynomial.mapRingHom f) W.toAffine.polynomial (W.map f).toAffine.polynomial
    (WeierstrassCurve.Affine.map_polynomial (W := W.toAffine) f)
  exact (polynomialCoefficient_isPushout f).paste_vert hroot

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.affineCoefficientMap
#print axioms VasiuICM.WeierstrassCubic.affineCoefficientMap_base
#print axioms VasiuICM.WeierstrassCubic.affineCoefficientMap_X
#print axioms VasiuICM.WeierstrassCubic.affineCoefficientMap_Y
#print axioms VasiuICM.WeierstrassCubic.affineCoefficient_isPushout

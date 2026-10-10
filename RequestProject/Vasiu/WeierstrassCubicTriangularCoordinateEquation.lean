import RequestProject.Vasiu.WeierstrassCubicOriginPoleFiltrationPolynomial
import Mathlib.Tactic.LinearCombination

/-! # Coefficient equations for actual triangular affine coordinate maps

The original quotient relation and its unique polynomial-pair normal form
force the leading square/cube relation. No field or reducedness hypothesis
is used, and the coordinate map is a map of the actual affine quotients.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic
open Polynomial
universe u
variable {A : Type u} [CommRing A] (W W' : WeierstrassCurve A)

theorem affineCoordinate_cubic_relation :
    affineY W ^ 2 +
      (algebraMap A (AffineCoordinateRing W) W.a₁ * affineX W +
        algebraMap A (AffineCoordinateRing W) W.a₃) * affineY W -
      (affineX W ^ 3 + algebraMap A (AffineCoordinateRing W) W.a₂ * affineX W ^ 2 +
        algebraMap A (AffineCoordinateRing W) W.a₄ * affineX W +
        algebraMap A (AffineCoordinateRing W) W.a₆) = 0 := by
  have h : affineQuotientMap W W.toAffine.polynomial = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  simpa only [WeierstrassCurve.Affine.polynomial, map_sub, map_add, map_mul,
    map_pow, affineQuotientMap_C_C, affineX, affineY] using h

def triangularCubicRemainderP (r b s t c : A) : A[X] :=
  C (c ^ 2 - b ^ 3) * X ^ 3 +
  C (c ^ 2 * W.a₂ + t ^ 2 + W'.a₁ * b * t - 3 * r * b ^ 2 - W'.a₂ * b ^ 2) * X ^ 2 +
  C (c ^ 2 * W.a₄ + 2 * s * t + W'.a₁ * (r * t + b * s) + W'.a₃ * t -
    3 * r ^ 2 * b - 2 * W'.a₂ * r * b - W'.a₄ * b) * X +
  C (c ^ 2 * W.a₆ + s ^ 2 + W'.a₁ * r * s + W'.a₃ * s - r ^ 3 -
    W'.a₂ * r ^ 2 - W'.a₄ * r - W'.a₆)

def triangularCubicRemainderQ (r b s t c : A) : A[X] :=
  C (2 * t * c + W'.a₁ * b * c - c ^ 2 * W.a₁) * X +
  C (2 * s * c + W'.a₁ * r * c + W'.a₃ * c - c ^ 2 * W.a₃)

theorem triangularCubicRemainder_evaluation (r b s t c : A) :
    affinePolynomialPair W (triangularCubicRemainderP W W' r b s t c)
      (triangularCubicRemainderQ W W' r b s t c) =
    (algebraMap A (AffineCoordinateRing W) s +
      algebraMap A (AffineCoordinateRing W) t * affineX W +
      algebraMap A (AffineCoordinateRing W) c * affineY W) ^ 2 +
    (algebraMap A (AffineCoordinateRing W) W'.a₁ *
      (algebraMap A (AffineCoordinateRing W) r +
        algebraMap A (AffineCoordinateRing W) b * affineX W) +
      algebraMap A (AffineCoordinateRing W) W'.a₃) *
    (algebraMap A (AffineCoordinateRing W) s +
      algebraMap A (AffineCoordinateRing W) t * affineX W +
      algebraMap A (AffineCoordinateRing W) c * affineY W) -
    ((algebraMap A (AffineCoordinateRing W) r +
      algebraMap A (AffineCoordinateRing W) b * affineX W) ^ 3 +
      algebraMap A (AffineCoordinateRing W) W'.a₂ *
        (algebraMap A (AffineCoordinateRing W) r +
          algebraMap A (AffineCoordinateRing W) b * affineX W) ^ 2 +
      algebraMap A (AffineCoordinateRing W) W'.a₄ *
        (algebraMap A (AffineCoordinateRing W) r +
          algebraMap A (AffineCoordinateRing W) b * affineX W) +
      algebraMap A (AffineCoordinateRing W) W'.a₆) := by
  have h := affineCoordinate_cubic_relation W
  simp only [affineX] at h
  simp only [affinePolynomialPair_eq, triangularCubicRemainderP,
    triangularCubicRemainderQ, map_add, map_mul, map_sub, map_pow, map_ofNat,
    affineQuotientMap_C_C, affineX]
  linear_combination -(algebraMap A (AffineCoordinateRing W) c) ^ 2 * h

theorem triangular_coordinates_remainder_zero
    (f : AffineCoordinateRing W' →+* AffineCoordinateRing W)
    (hf : ∀ a, f (algebraMap A (AffineCoordinateRing W') a) =
      algebraMap A (AffineCoordinateRing W) a)
    (r b s t c : A)
    (hx : f (affineX W') = algebraMap A (AffineCoordinateRing W) r +
      algebraMap A (AffineCoordinateRing W) b * affineX W)
    (hy : f (affineY W') = algebraMap A (AffineCoordinateRing W) s +
      algebraMap A (AffineCoordinateRing W) t * affineX W +
      algebraMap A (AffineCoordinateRing W) c * affineY W) :
    triangularCubicRemainderP W W' r b s t c = 0 ∧
      triangularCubicRemainderQ W W' r b s t c = 0 := by
  have h := congrArg f (affineCoordinate_cubic_relation W')
  simp only [map_sub, map_add, map_mul, map_pow, map_zero, hf, hx, hy] at h
  have hp : affinePolynomialPair W (triangularCubicRemainderP W W' r b s t c)
      (triangularCubicRemainderQ W W' r b s t c) = affinePolynomialPair W 0 0 := by
    rw [triangularCubicRemainder_evaluation, h]
    simp only [affinePolynomialPair, map_zero, zero_mul, add_zero]
  have he : (triangularCubicRemainderP W W' r b s t c,
      triangularCubicRemainderQ W W' r b s t c) = ((0 : A[X]), (0 : A[X])) := by
    apply affinePolynomialPair_injective W
    exact hp
  exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩

theorem triangular_coordinates_leading_relation
    (f : AffineCoordinateRing W' →+* AffineCoordinateRing W)
    (hf : ∀ a, f (algebraMap A (AffineCoordinateRing W') a) =
      algebraMap A (AffineCoordinateRing W) a)
    (r b s t c : A)
    (hx : f (affineX W') = algebraMap A (AffineCoordinateRing W) r +
      algebraMap A (AffineCoordinateRing W) b * affineX W)
    (hy : f (affineY W') = algebraMap A (AffineCoordinateRing W) s +
      algebraMap A (AffineCoordinateRing W) t * affineX W +
      algebraMap A (AffineCoordinateRing W) c * affineY W) : c ^ 2 = b ^ 3 := by
  have h := congrArg (fun p : A[X] => p.coeff 3)
    (triangular_coordinates_remainder_zero W W' f hf r b s t c hx hy).1
  simp only [triangularCubicRemainderP, coeff_add,
    coeff_C_mul, coeff_X, coeff_C, coeff_zero] at h
  norm_num at h
  exact sub_eq_zero.mp h

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.triangular_coordinates_remainder_zero
#print axioms VasiuICM.WeierstrassCubic.triangular_coordinates_leading_relation

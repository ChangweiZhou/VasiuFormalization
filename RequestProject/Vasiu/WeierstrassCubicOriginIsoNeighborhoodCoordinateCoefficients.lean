import RequestProject.Vasiu.WeierstrassCubicOriginPoleFiltration

/-! # Coefficients of the actual affine linear coordinates

The original polynomial-pair normal form identifies all three coefficients
of a + b*x + c*y. Generic ring identities keep subsequent substitution
normalization independent of the concrete coordinate-ring implementation.

Source-only: this new module has not yet been compiler-checked.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic
open Polynomial
universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

theorem affineLinearCoordinates_injective (a b c a' b' c' : A)
    (h : algebraMap A (AffineCoordinateRing W) a +
        algebraMap A (AffineCoordinateRing W) b * affineX W +
        algebraMap A (AffineCoordinateRing W) c * affineY W =
      algebraMap A (AffineCoordinateRing W) a' +
        algebraMap A (AffineCoordinateRing W) b' * affineX W +
        algebraMap A (AffineCoordinateRing W) c' * affineY W) :
    a = a' ∧ b = b' ∧ c = c' := by
  have hpq : (C a + C b * X, C c) = (C a' + C b' * X, C c') :=
    affinePolynomialPair_injective W (by
      change affinePolynomialPair W (C a + C b * X) (C c) =
        affinePolynomialPair W (C a' + C b' * X) (C c')
      rw [affinePolynomialPair_linear W a b c, affinePolynomialPair_linear W a' b' c']
      exact h)
  have hp := congrArg (fun pq : A[X] × A[X] => pq.1) hpq
  have hq := congrArg (fun pq : A[X] × A[X] => pq.2) hpq
  refine ⟨?_, ?_, ?_⟩
  · simpa using! congrArg (fun p : A[X] => p.coeff 0) hp
  · simpa using! congrArg (fun p : A[X] => p.coeff 1) hp
  · simpa using! congrArg (fun p : A[X] => p.coeff 0) hq

theorem ringHom_linear_substitute {B : Type*} [CommRing B]
    (ι : A →+* B) (x : B) (r b r' b' : A) :
    ι r' + ι b' * (ι r + ι b * x) = ι (r' + b' * r) + ι (b' * b) * x := by
  simp only [map_add, map_mul]
  ring

theorem ringHom_triangular_substitute {B : Type*} [CommRing B]
    (ι : A →+* B) (x y : B) (r b s t c s' t' c' : A) :
    ι s' + ι t' * (ι r + ι b * x) + ι c' * (ι s + ι t * x + ι c * y) =
      ι (s' + t' * r + c' * s) + ι (t' * b + c' * t) * x + ι (c' * c) * y := by
  simp only [map_add, map_mul]
  ring

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.affineLinearCoordinates_injective

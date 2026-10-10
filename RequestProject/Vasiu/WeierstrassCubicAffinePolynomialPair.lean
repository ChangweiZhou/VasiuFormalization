import RequestProject.Vasiu.WeierstrassCubicChartAlgebra
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

/-! # Polynomial normal form in the original affine coordinate ring

The existing monic-coordinate-ring basis gives a unique p(x) + q(x)y
expression in the actual original affine quotient, over every commutative
coefficient ring. This adapter identifies the existing basis with the
original quotient map; it makes no pole-filtration assumption.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic
open Polynomial
open scoped Polynomial.Bivariate
universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

def affinePolynomialPair (p q : A[X]) : AffineCoordinateRing W :=
  affineQuotientMap W (C p + C q * X)

theorem affinePolynomialPair_eq (p q : A[X]) :
    affinePolynomialPair W p q =
      affineQuotientMap W (C p) + affineQuotientMap W (C q) * affineY W := by
  simp only [affinePolynomialPair, map_add, map_mul, affineY]

private theorem affinePolynomialPair_eq_basis (p q : A[X]) :
    affinePolynomialPair W p q =
      (show AffineCoordinateRing W from
        p • (1 : W.toAffine.CoordinateRing) +
          q • WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine X) := by
  change WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine (C p + C q * X) = _
  simp only [WeierstrassCurve.Affine.CoordinateRing.smul, map_add, map_mul, mul_one]

theorem affinePolynomialPair_injective :
    Function.Injective (fun pq : A[X] × A[X] => affinePolynomialPair W pq.1 pq.2) := by
  intro pq rs h
  have hz : (pq.1 - rs.1) • (1 : W.toAffine.CoordinateRing) +
      (pq.2 - rs.2) • WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine X = 0 := by
    have hh := sub_eq_zero.mpr h
    change affinePolynomialPair W pq.1 pq.2 - affinePolynomialPair W rs.1 rs.2 = 0 at hh
    rw [affinePolynomialPair_eq_basis, affinePolynomialPair_eq_basis] at hh
    change (pq.1 • (1 : W.toAffine.CoordinateRing) +
      pq.2 • WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine X) -
      (rs.1 • (1 : W.toAffine.CoordinateRing) +
        rs.2 • WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine X) = 0 at hh
    rw [sub_smul, sub_smul]
    calc
      _ = (pq.1 • (1 : W.toAffine.CoordinateRing) +
          pq.2 • WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine X) -
          (rs.1 • (1 : W.toAffine.CoordinateRing) +
            rs.2 • WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine X) := by abel
      _ = 0 := hh
  obtain ⟨hp, hq⟩ := WeierstrassCurve.Affine.CoordinateRing.smul_basis_eq_zero hz
  exact Prod.ext (sub_eq_zero.mp hp) (sub_eq_zero.mp hq)

theorem exists_affinePolynomialPair (f : AffineCoordinateRing W) :
    ∃ pq : A[X] × A[X], affinePolynomialPair W pq.1 pq.2 = f := by
  obtain ⟨p, q, h⟩ := WeierstrassCurve.Affine.CoordinateRing.exists_smul_basis_eq
    (show W.toAffine.CoordinateRing from f)
  exact ⟨(p, q), (affinePolynomialPair_eq_basis W p q).trans h⟩

theorem existsUnique_affinePolynomialPair (f : AffineCoordinateRing W) :
    ∃! pq : A[X] × A[X], affinePolynomialPair W pq.1 pq.2 = f := by
  obtain ⟨pq, hpq⟩ := exists_affinePolynomialPair W f
  exact ⟨pq, hpq, fun rs hrs => affinePolynomialPair_injective W (hrs.trans hpq.symm)⟩

end VasiuICM.WeierstrassCubic

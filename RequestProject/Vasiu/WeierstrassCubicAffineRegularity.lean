import RequestProject.Vasiu.WeierstrassCubicChartAlgebra
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Localization.Away.Basic

/-! # A regular coordinate difference on the actual affine cubic

The actual quotient is free over the polynomial ring in X, since the cubic
is monic in Y. Consequently X-c is a nonzerodivisor over every commutative
coefficient ring, and its actual localization map is injective. This is a
component for later scheme-theoretic equality proofs, not an associativity
or product-localization theorem.
-/
noncomputable section
namespace VasiuICM.WeierstrassCubic
open scoped Polynomial
universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

theorem affineCoordinateRing_free_over_polynomial :
    Module.Free A[X] (AffineCoordinateRing W) := by
  change Module.Free A[X] (AdjoinRoot W.toAffine.polynomial)
  exact W.toAffine.monic_polynomial.free_adjoinRoot

theorem affineCoordinateRing_flat_over_base : Module.Flat A (AffineCoordinateRing W) := by
  letI := affineCoordinateRing_free_over_polynomial W
  exact Module.Flat.trans A A[X] (AffineCoordinateRing W)

theorem affineX_sub_base_isRegular (c : A) :
    IsRegular (affineX W-algebraMap A (AffineCoordinateRing W) c) := by
  letI := affineCoordinateRing_free_over_polynomial W
  have hscalar : IsSMulRegular (AffineCoordinateRing W) (Polynomial.X-Polynomial.C c) :=
    Module.Flat.isSMulRegular_of_isRegular
      (R := A[X]) (M := AffineCoordinateRing W) (Polynomial.monic_X_sub_C c).isRegular
  have hmap : algebraMap A[X] (AffineCoordinateRing W) (Polynomial.X-Polynomial.C c) =
      affineX W-algebraMap A (AffineCoordinateRing W) c := by
    rw [map_sub]
    rfl
  have hsmul (z : AffineCoordinateRing W) :
      (Polynomial.X-Polynomial.C c) • z =
        algebraMap A[X] (AffineCoordinateRing W) (Polynomial.X-Polynomial.C c)*z := by
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
    rw [AdjoinRoot.smul_mk, Polynomial.smul_eq_C_mul, map_mul]
    rfl
  constructor
  · intro x y h
    apply hscalar
    simpa only [hsmul, hmap] using! h
  · intro x y h
    apply hscalar
    change (Polynomial.X-Polynomial.C c) • x = (Polynomial.X-Polynomial.C c) • y
    change x*(affineX W-algebraMap A (AffineCoordinateRing W) c) =
      y*(affineX W-algebraMap A (AffineCoordinateRing W) c) at h
    rw [hsmul, hsmul, hmap]
    calc
      (affineX W-algebraMap A (AffineCoordinateRing W) c)*x =
          x*(affineX W-algebraMap A (AffineCoordinateRing W) c) :=
        mul_comm (affineX W-algebraMap A (AffineCoordinateRing W) c) x
      _ = y*(affineX W-algebraMap A (AffineCoordinateRing W) c) := h
      _ = (affineX W-algebraMap A (AffineCoordinateRing W) c)*y :=
        mul_comm y (affineX W-algebraMap A (AffineCoordinateRing W) c)

theorem affineX_sub_base_localization_injective (c : A) :
    Function.Injective (algebraMap (AffineCoordinateRing W)
      (Localization.Away (affineX W-algebraMap A (AffineCoordinateRing W) c))) :=
  IsLocalization.injective (M := Submonoid.powers
    (affineX W-algebraMap A (AffineCoordinateRing W) c)) _
    (Submonoid.powers_le.mpr (affineX_sub_base_isRegular W c).mem_nonZeroDivisors)

end VasiuICM.WeierstrassCubic

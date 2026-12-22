import RequestProject.Vasiu.WeierstrassSplitThreeDivisionCoefficientDivisibility
import RequestProject.Vasiu.WeierstrassSplitThreeDivisionCubicRoots
import RequestProject.Vasiu.PrimeCubeDividingSquare
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic

/-! Weighted scaling of the actual split three-division polynomial and point
equations. The normalized residue cubic equations are derived from the actual
y coordinates, not assumed from splitting alone.
-/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
namespace VasiuICM.WeierstrassWeightedThreeDivisionScaling
open Polynomial WeierstrassCurve
variable {R : Type*} [CommRing R] [IsDomain R]

lemma scaled_threeDivision_split (W V : WeierstrassCurve R)
    [W.IsShortNF] [V.IsShortNF] (π : R) (hπ : π ≠ 0)
    (hA : W.a₄ = π ^ 2 * V.a₄) (hB : W.a₆ = π ^ 3 * V.a₆)
    (xs zs : Fin 4 → R) (hx : ∀ i, xs i = π * zs i)
    (hs : W.Ψ₃ = C 3 * ∏ i : Fin 4, (X - C (xs i))) :
    V.Ψ₃ = C 3 * ∏ i : Fin 4, (X - C (zs i)) := by
  apply mul_left_cancel₀ (pow_ne_zero 4 (Polynomial.C_ne_zero.mpr hπ))
  calc
    (C π) ^ 4 * V.Ψ₃ = W.Ψ₃.eval₂ C (C π * X) := by
      simp only [WeierstrassCurve.Ψ₃, eval₂_add, eval₂_mul, eval₂_pow,
        eval₂_ofNat, eval₂_C, eval₂_X, eval₂_zero, eval₂_neg,
        W.b₂_of_isShortNF, W.b₄_of_isShortNF, W.b₆_of_isShortNF,
        W.b₈_of_isShortNF, V.b₂_of_isShortNF, V.b₄_of_isShortNF,
        V.b₆_of_isShortNF, V.b₈_of_isShortNF, hA, hB,
        C_mul, C_pow, C_neg, C_ofNat, C_0]
      ring
    _ = (C 3 * ∏ i : Fin 4, (X - C (xs i))).eval₂ C (C π * X) :=
      congrArg (fun p : R[X] => p.eval₂ C (C π * X)) hs
    _ = (C π) ^ 4 * (C 3 * ∏ i : Fin 4, (X - C (zs i))) := by
      simp only [eval₂_one, eval₂_mul, eval₂_C, eval₂_finset_prod, eval₂_sub, eval₂_X,
        hx, C_mul, Fin.prod_univ_succ, Fin.prod_univ_zero]
      ring

/-- Actual y coordinates become π²-divisible after the first weighted scaling,
and the normalized cubic value is π times a square. -/
lemma scaled_point_cubic (W V : WeierstrassCurve R) [W.IsShortNF]
    (π : R) (hπ : Prime π)
    (hA : W.a₄ = π ^ 2 * V.a₄) (hB : W.a₆ = π ^ 3 * V.a₆)
    {x y z : R} (hx : x = π * z) (hy : W.toAffine.Equation x y) :
    ∃ w : R, y = π ^ 2 * w ∧ z ^ 3 + V.a₄ * z + V.a₆ = π * w ^ 2 := by
  have he : y ^ 2 = x ^ 3 + W.a₄ * x + W.a₆ := by
    simpa [Affine.equation_iff, W.a₁_of_isShortNF, W.a₂_of_isShortNF,
      W.a₃_of_isShortNF] using hy
  have hd : π ^ 3 ∣ y ^ 2 := by
    refine ⟨z ^ 3 + V.a₄ * z + V.a₆, ?_⟩
    rw [he, hx, hA, hB]
    ring
  obtain ⟨w, hw⟩ := prime_square_dvd_of_cube_dvd_square hπ hd
  refine ⟨w, hw, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 3 hπ.ne_zero)
  calc
    π ^ 3 * (z ^ 3 + V.a₄ * z + V.a₆) = y ^ 2 := by
      rw [he, hx, hA, hB]
      ring
    _ = π ^ 3 * (π * w ^ 2) := by rw [hw]; ring

end VasiuICM.WeierstrassWeightedThreeDivisionScaling
#print axioms VasiuICM.WeierstrassWeightedThreeDivisionScaling.scaled_threeDivision_split
#print axioms VasiuICM.WeierstrassWeightedThreeDivisionScaling.scaled_point_cubic

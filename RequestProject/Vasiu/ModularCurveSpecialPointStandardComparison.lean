import RequestProject.Vasiu.ModularCurveSpecialPointTorus
import RequestProject.Vasiu.ComplexMultiplicationTorus

/-!
# The general special-point CM torus recovers the standard `ℚ(i)` torus

`ComplexMultiplicationTorus` cuts the quadratic CM subgroup of represented
`GL₂` out by the two matrix-shape equations `x₀₀ = x₁₁` and `x₀₁ = -x₁₀`; it is
the torus of the single standard special point `√-1`.
`ModularCurveSpecialPointCentralizer` instead builds, for an arbitrary special
point, the centralizer of that point's rational witness.

This module checks that the two constructions agree where they overlap: for the
standard rational complex structure `!![0, -1; 1, 0]` the centralizer subgroup
and the shape subgroup have the same points over every commutative
`ℚ`-algebra.  So the general construction is a genuine extension of the one the
development already uses, and not a competing object.
-/

namespace VasiuICM

namespace ModularCurveSpecialPointStandardComparison

open ModularCurveShimura

/-- Commuting with the standard rational complex structure is exactly the
matrix-shape condition of the `ℚ(i)` torus. -/
theorem commute_rationalImaginary_iff {B : Type*} [CommRing B] [Algebra ℚ B]
    (M : Matrix (Fin 2) (Fin 2) B) :
    M * rationalImaginaryMatrix.map (algebraMap ℚ B) =
        rationalImaginaryMatrix.map (algebraMap ℚ B) * M ↔
      M 0 0 = M 1 1 ∧ M 0 1 = -M 1 0 := by
  have h01 : rationalImaginaryMatrix.map (algebraMap ℚ B) 0 1 = -1 := by
    simp [rationalImaginaryMatrix]
  have h10 : rationalImaginaryMatrix.map (algebraMap ℚ B) 1 0 = 1 := by
    simp [rationalImaginaryMatrix]
  have h00 : rationalImaginaryMatrix.map (algebraMap ℚ B) 0 0 = 0 := by
    simp [rationalImaginaryMatrix]
  have h11 : rationalImaginaryMatrix.map (algebraMap ℚ B) 1 1 = 0 := by
    simp [rationalImaginaryMatrix]
  constructor
  · intro h
    have e00 := congrArg (fun N : Matrix (Fin 2) (Fin 2) B => N 0 0) h
    have e01 := congrArg (fun N : Matrix (Fin 2) (Fin 2) B => N 0 1) h
    simp only [Matrix.mul_apply, Fin.sum_univ_two, h00, h01, h10, h11] at e00 e01
    constructor
    · linear_combination -e01
    · linear_combination e00
  · rintro ⟨hd, ho⟩
    refine RationalMatrixCentralizer.matrix_fin_two_ext _ _ ?_ ?_ ?_ ?_ <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, h00, h01, h10, h11]
    · linear_combination ho
    · linear_combination -hd
    · linear_combination -hd
    · linear_combination -ho

/-- **The two constructions agree at the standard special point.**  The
centralizer subgroup of the standard rational complex structure and the
matrix-shape `ℚ(i)` torus have the same points over every commutative
`ℚ`-algebra. -/
theorem centralizer_points_eq_shape_points {B : Type*} [CommRing B] [Algebra ℚ B]
    (g : RationalMatrixCentralizer.ambientGroup.Points B) :
    g ∈ (RationalMatrixCentralizer.closedSubgroup rationalImaginaryMatrix).points B ↔
      g ∈ (ComplexMultiplicationTorus.closedSubgroup ℚ).points B := by
  rw [RationalMatrixCentralizer.mem_closedSubgroup_points_iff_commutes,
    ComplexMultiplicationTorus.mem_closedSubgroup_points_iff_matrix_shape,
    commute_rationalImaginary_iff]

end ModularCurveSpecialPointStandardComparison

end VasiuICM

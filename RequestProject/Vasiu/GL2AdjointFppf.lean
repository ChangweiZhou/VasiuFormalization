import RequestProject.Vasiu.GL2AdjointGroup
import RequestProject.Concrete.AffineGroupProperties

/-!
# Fppf quotient theorem for the represented rational PGL2

This module proves the two coordinate-ring properties of the standard
represented quotient `GL2 -> PGL2`.  Finite presentation follows from the
finite-type adjoint image and the explicit finite presentation of the
localized polynomial coordinate algebra of `GL2`.  Faithful flatness is the
remaining scalar-torsor argument.
-/

namespace VasiuICM
namespace GL2Adjoint

open scoped Matrix

noncomputable local instance : HopfAlgebra ℚ
    (GeneralLinearCoordinate.Coordinate (Fin 2) ℚ) :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 2) ℚ

noncomputable local instance : HopfAlgebra ℚ
    (GeneralLinearCoordinate.Coordinate (Fin 3) ℚ) :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 3) ℚ

local notation "g" =>
  GeneralLinearCoordinate.universalMatrixUnit (Fin 2) ℚ
local notation "C2" => GeneralLinearCoordinate.Coordinate (Fin 2) ℚ

/-- The diagonal coefficient of the universal adjoint representation. -/
theorem universalAdjointMatrix_00 :
    universalAdjointMatrix 0 0 =
      g 0 0 * (g⁻¹) 0 0 - g 0 1 * (g⁻¹) 1 0 := by
  rw [universalAdjointMatrix, representation_apply_eq_coord]
  change (conjugate g
    ((sl2CoordLinearEquiv _).symm (Pi.single 0 1))).1 0 0 = _
  change (((g : Matrix (Fin 2) (Fin 2) C2) *
    ((sl2CoordLinearEquiv C2).symm (Pi.single 0 1)).1 *
      ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) C2) :
        Matrix (Fin 2) (Fin 2) C2)) 0 0) = _
  simp [sl2CoordLinearEquiv, Matrix.mul_apply, Fin.sum_univ_two, Pi.single,
    sub_eq_add_neg]

theorem universalAdjointMatrix_02 :
    universalAdjointMatrix 0 2 = g 0 1 * (g⁻¹) 0 0 := by
  rw [universalAdjointMatrix, representation_apply_eq_coord]
  change (conjugate g
    ((sl2CoordLinearEquiv _).symm (Pi.single 2 1))).1 0 0 = _
  change (((g : Matrix (Fin 2) (Fin 2) C2) *
    ((sl2CoordLinearEquiv C2).symm (Pi.single 2 1)).1 *
      ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) C2) :
        Matrix (Fin 2) (Fin 2) C2)) 0 0) = _
  simp [sl2CoordLinearEquiv, Matrix.mul_apply, Fin.sum_univ_two, Pi.single]

theorem universalAdjointMatrix_20 :
    universalAdjointMatrix 2 0 =
      g 1 0 * (g⁻¹) 0 0 - g 1 1 * (g⁻¹) 1 0 := by
  rw [universalAdjointMatrix, representation_apply_eq_coord]
  change (conjugate g
    ((sl2CoordLinearEquiv _).symm (Pi.single 0 1))).1 1 0 = _
  change (((g : Matrix (Fin 2) (Fin 2) C2) *
    ((sl2CoordLinearEquiv C2).symm (Pi.single 0 1)).1 *
      ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) C2) :
        Matrix (Fin 2) (Fin 2) C2)) 1 0) = _
  simp [sl2CoordLinearEquiv, Matrix.mul_apply, Fin.sum_univ_two, Pi.single,
    sub_eq_add_neg]

theorem universalAdjointMatrix_22 :
    universalAdjointMatrix 2 2 = g 1 1 * (g⁻¹) 0 0 := by
  rw [universalAdjointMatrix, representation_apply_eq_coord]
  change (conjugate g
    ((sl2CoordLinearEquiv _).symm (Pi.single 2 1))).1 1 0 = _
  change (((g : Matrix (Fin 2) (Fin 2) C2) *
    ((sl2CoordLinearEquiv C2).symm (Pi.single 2 1)).1 *
      ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) C2) :
        Matrix (Fin 2) (Fin 2) C2)) 1 0) = _
  simp [sl2CoordLinearEquiv, Matrix.mul_apply, Fin.sum_univ_two, Pi.single]

theorem universalAdjointMatrix_10 :
    universalAdjointMatrix 1 0 =
      g 0 0 * (g⁻¹) 0 1 - g 0 1 * (g⁻¹) 1 1 := by
  rw [universalAdjointMatrix, representation_apply_eq_coord]
  change (conjugate g
    ((sl2CoordLinearEquiv _).symm (Pi.single 0 1))).1 0 1 = _
  change (((g : Matrix (Fin 2) (Fin 2) C2) *
    ((sl2CoordLinearEquiv C2).symm (Pi.single 0 1)).1 *
      ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) C2) :
        Matrix (Fin 2) (Fin 2) C2)) 0 1) = _
  simp [sl2CoordLinearEquiv, Matrix.mul_apply, Fin.sum_univ_two, Pi.single,
    sub_eq_add_neg]

theorem universalAdjointMatrix_01 :
    universalAdjointMatrix 0 1 = g 0 0 * (g⁻¹) 1 0 := by
  rw [universalAdjointMatrix, representation_apply_eq_coord]
  change (conjugate g
    ((sl2CoordLinearEquiv _).symm (Pi.single 1 1))).1 0 0 = _
  change (((g : Matrix (Fin 2) (Fin 2) C2) *
    ((sl2CoordLinearEquiv C2).symm (Pi.single 1 1)).1 *
      ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) C2) :
        Matrix (Fin 2) (Fin 2) C2)) 0 0) = _
  simp [sl2CoordLinearEquiv, Matrix.mul_apply, Fin.sum_univ_two, Pi.single]

theorem universalAdjointMatrix_11 :
    universalAdjointMatrix 1 1 = g 0 0 * (g⁻¹) 1 1 := by
  rw [universalAdjointMatrix, representation_apply_eq_coord]
  change (conjugate g
    ((sl2CoordLinearEquiv _).symm (Pi.single 1 1))).1 0 1 = _
  change (((g : Matrix (Fin 2) (Fin 2) C2) *
    ((sl2CoordLinearEquiv C2).symm (Pi.single 1 1)).1 *
      ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) C2) :
        Matrix (Fin 2) (Fin 2) C2)) 0 1) = _
  simp [sl2CoordLinearEquiv, Matrix.mul_apply, Fin.sum_univ_two, Pi.single]

theorem half_universalAdjointMatrix_20 :
    (2 : ℚ)⁻¹ • universalAdjointMatrix 2 0 =
      g 1 0 * (g⁻¹) 0 0 := by
  rw [universalAdjointMatrix_20]
  have hmat :
      (g : Matrix (Fin 2) (Fin 2) C2) *
          ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) C2) :
            Matrix (Fin 2) (Fin 2) C2) = 1 := by
    exact congrArg Units.val (show g * g⁻¹ = 1 by simp)
  have hmul := congrArg
    (fun M : Matrix (Fin 2) (Fin 2) C2 => M 1 0) hmat
  simp [Matrix.mul_apply, Fin.sum_univ_two] at hmul
  rw [Algebra.smul_def]
  let A : C2 := g 1 0 * (g⁻¹) 0 0
  let B : C2 := g 1 1 * (g⁻¹) 1 0
  change A + B = 0 at hmul
  change (algebraMap ℚ C2) (2 : ℚ)⁻¹ * (A - B) = A
  calc
    (algebraMap ℚ C2 (2 : ℚ)⁻¹) * (A - B) =
      ((algebraMap ℚ C2 (2 : ℚ)⁻¹) +
        (algebraMap ℚ C2 (2 : ℚ)⁻¹)) * A -
          (algebraMap ℚ C2 (2 : ℚ)⁻¹) * (A + B) := by ring
    _ = _ := by rw [hmul, mul_zero, sub_zero, ← map_add]; norm_num

theorem half_universalAdjointMatrix_10 :
    (2 : ℚ)⁻¹ • universalAdjointMatrix 1 0 =
      g 0 0 * (g⁻¹) 0 1 := by
  rw [universalAdjointMatrix_10]
  have hmat :
      (g : Matrix (Fin 2) (Fin 2) C2) *
          ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) C2) :
            Matrix (Fin 2) (Fin 2) C2) = 1 := by
    exact congrArg Units.val (show g * g⁻¹ = 1 by simp)
  have hmul := congrArg
    (fun M : Matrix (Fin 2) (Fin 2) C2 => M 0 1) hmat
  simp [Matrix.mul_apply, Fin.sum_univ_two] at hmul
  rw [Algebra.smul_def]
  let A : C2 := g 0 0 * (g⁻¹) 0 1
  let B : C2 := g 0 1 * (g⁻¹) 1 1
  change A + B = 0 at hmul
  change (algebraMap ℚ C2) (2 : ℚ)⁻¹ * (A - B) = A
  calc
    (algebraMap ℚ C2 (2 : ℚ)⁻¹) * (A - B) =
      ((algebraMap ℚ C2 (2 : ℚ)⁻¹) +
        (algebraMap ℚ C2 (2 : ℚ)⁻¹)) * A -
          (algebraMap ℚ C2 (2 : ℚ)⁻¹) * (A + B) := by ring
    _ = _ := by rw [hmul, mul_zero, sub_zero, ← map_add]; norm_num

/-- A coordinate class of the represented adjoint image. -/
noncomputable def adjointEntry (i j : Fin 3) : pgl2.Coord := by
  change GeneralLinearCoordinate.Coordinate (Fin 3) ℚ ⧸ adjointKernel.toIdeal
  exact adjointKernel.mkAlgHom
    (GeneralLinearCoordinate.entry (Fin 3) ℚ i j)

theorem adjointQuotient_adjointEntry (i j : Fin 3) :
    adjointQuotient (adjointEntry i j) = universalAdjointMatrix i j := by
  change adjointBialgHom
      (GeneralLinearCoordinate.entry (Fin 3) ℚ i j) = _
  exact coordinatePullback_entry i j

/-- First invariant chart function for the scalar quotient. -/
noncomputable def chartU : pgl2.Coord :=
  (2 : ℚ)⁻¹ • (adjointEntry 0 0 + 1)

/-- Second invariant chart function for the scalar quotient. -/
noncomputable def chartV : pgl2.Coord :=
  (2 : ℚ)⁻¹ • (adjointEntry 0 0 - 1)

/-- The two invariant chart functions generate the unit ideal. -/
theorem chartU_sub_chartV : chartU - chartV = 1 := by
  rw [chartU, chartV]
  module

/-- On `GL2`, the first chart function is the product of the upper-left
coordinate with the corresponding inverse-matrix coordinate. -/
theorem adjointQuotient_chartU :
    adjointQuotient chartU = g 0 0 * (g⁻¹) 0 0 := by
  rw [chartU, map_smul, map_add, map_one]
  rw [adjointQuotient_adjointEntry]
  change (2 : ℚ)⁻¹ • (universalAdjointMatrix 0 0 + 1) = _
  rw [universalAdjointMatrix_00]
  have hmat :
      (g : Matrix (Fin 2) (Fin 2) C2) *
          ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) C2) :
            Matrix (Fin 2) (Fin 2) C2) = 1 := by
    exact congrArg Units.val (show g * g⁻¹ = 1 by simp)
  have hmul := congrArg
    (fun M : Matrix (Fin 2) (Fin 2) C2 => M 0 0) hmat
  simp [Matrix.mul_apply, Fin.sum_univ_two] at hmul
  rw [← hmul]
  rw [Algebra.smul_def]
  let A : C2 := g 0 0 * (g⁻¹) 0 0
  let B : C2 := g 0 1 * (g⁻¹) 1 0
  change (algebraMap ℚ C2) (2 : ℚ)⁻¹ * (A - B + (A + B)) = A
  calc
    (algebraMap ℚ C2 (2 : ℚ)⁻¹) * (A - B + (A + B)) =
      ((algebraMap ℚ C2 (2 : ℚ)⁻¹) +
        (algebraMap ℚ C2 (2 : ℚ)⁻¹)) * A := by ring
    _ = _ := by rw [← map_add]; norm_num

/-- On `GL2`, the second chart function is the complementary product of an
off-diagonal coordinate with its inverse-matrix coordinate. -/
theorem adjointQuotient_chartV :
    adjointQuotient chartV = -(g 0 1 * (g⁻¹) 1 0) := by
  rw [chartV, map_smul, map_sub, map_one]
  rw [adjointQuotient_adjointEntry]
  change (2 : ℚ)⁻¹ • (universalAdjointMatrix 0 0 - 1) = _
  rw [universalAdjointMatrix_00]
  have hmat :
      (g : Matrix (Fin 2) (Fin 2) C2) *
          ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) C2) :
            Matrix (Fin 2) (Fin 2) C2) = 1 := by
    exact congrArg Units.val (show g * g⁻¹ = 1 by simp)
  have hmul := congrArg
    (fun M : Matrix (Fin 2) (Fin 2) C2 => M 0 0) hmat
  simp [Matrix.mul_apply, Fin.sum_univ_two] at hmul
  rw [← hmul]
  rw [Algebra.smul_def]
  let A : C2 := g 0 0 * (g⁻¹) 0 0
  let B : C2 := g 0 1 * (g⁻¹) 1 0
  change (algebraMap ℚ C2) (2 : ℚ)⁻¹ * (A - B - (A + B)) = -B
  calc
    (algebraMap ℚ C2 (2 : ℚ)⁻¹) * (A - B - (A + B)) =
      -((algebraMap ℚ C2 (2 : ℚ)⁻¹) +
        (algebraMap ℚ C2 (2 : ℚ)⁻¹)) * B := by ring
    _ = _ := by rw [← map_add]; norm_num

/-- The coordinate map of the represented quotient `GL2 -> PGL2` is finitely
presented. -/
theorem adjointQuotient_finitePresentation :
    adjointQuotient.coordRingHom.FinitePresentation := by
  apply RingHom.FinitePresentation.of_comp_finiteType
    (algebraMap ℚ pgl2.Coord)
  · have hcomp : adjointQuotient.coordRingHom.comp
        (algebraMap ℚ pgl2.Coord) = algebraMap ℚ gl2.Coord := by
      ext x
      exact AlgHomClass.commutes adjointQuotient x
    rw [hcomp]
    apply RingHom.finitePresentation_algebraMap.mpr
    change Algebra.FinitePresentation ℚ
      (GeneralLinearCoordinate.Coordinate (Fin 2) ℚ)
    letI : Algebra
        (GeneralLinearCoordinate.MatrixPolynomial (Fin 2) ℚ)
        (GeneralLinearCoordinate.Coordinate (Fin 2) ℚ) :=
      GeneralLinearCoordinate.coordinateAlgebraPolynomial (Fin 2) ℚ
    letI : IsScalarTower ℚ
        (GeneralLinearCoordinate.MatrixPolynomial (Fin 2) ℚ)
        (GeneralLinearCoordinate.Coordinate (Fin 2) ℚ) :=
      GeneralLinearCoordinate.coordinateScalarTower (Fin 2) ℚ
    haveI : Algebra.FinitePresentation
        (GeneralLinearCoordinate.MatrixPolynomial (Fin 2) ℚ)
        (GeneralLinearCoordinate.Coordinate (Fin 2) ℚ) :=
      IsLocalization.Away.finitePresentation
        (GeneralLinearCoordinate.universalDeterminant (Fin 2) ℚ)
    exact Algebra.FinitePresentation.trans ℚ
      (GeneralLinearCoordinate.MatrixPolynomial (Fin 2) ℚ)
      (GeneralLinearCoordinate.Coordinate (Fin 2) ℚ)
  · exact RingHom.finiteType_algebraMap.mpr inferInstance

end GL2Adjoint
end VasiuICM

import RequestProject.Vasiu.WholeChartFractionBasis
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Literal multiplication matrices of the whole chart basis commute with
its actual fraction-field extension. No matrix comparison is assumed. -/
noncomputable section
open scoped nonZeroDivisors
namespace VasiuICM.RationalExtension
variable (P B E F : Type*) [CommRing P] [IsDomain P]
  [CommRing B] [IsDomain B] [Algebra P B]
  [Module.Finite P B] [Module.IsTorsionFree P B]
  [Field E] [Algebra P E] [IsFractionRing P E]
  [Field F] [Algebra B F] [IsFractionRing B F]
  [Algebra P F] [IsScalarTower P B F]
  [Algebra E F] [IsScalarTower P E F]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem wholeChartFractionBasis_leftMulMatrix (b : Module.Basis ι P B) (x : B) :
    Algebra.leftMulMatrix (wholeChartFractionBasis P B E F b) (algebraMap B F x) =
      (Algebra.leftMulMatrix b x).map (algebraMap P E) := by
  ext i j
  simp only [Algebra.leftMulMatrix_eq_repr_mul, Matrix.map_apply,
    wholeChartFractionBasis_apply, ← map_mul, wholeChartFractionBasis_repr]

end VasiuICM.RationalExtension
#print axioms VasiuICM.RationalExtension.wholeChartFractionBasis_leftMulMatrix

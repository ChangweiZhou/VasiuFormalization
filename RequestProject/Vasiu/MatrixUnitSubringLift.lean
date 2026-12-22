import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! Lift the SAME invertible matrix to a subring when BOTH its entries
and inverse entries lie there. No denominator clearing is substituted for
inverse integrality. -/
noncomputable section
namespace VasiuICM
variable {K : Type*} [CommRing K] (S : Subring K)
variable {n : Type*} [Fintype n] [DecidableEq n]
variable (g : Matrix.GeneralLinearGroup n K)
variable (hval : ∀ i j, g.val i j ∈ S) (hinv : ∀ i j, (g⁻¹).val i j ∈ S)

def matrixUnitSubringLift : Matrix.GeneralLinearGroup n S where
  val := fun i j => ⟨g.val i j, hval i j⟩
  inv := fun i j => ⟨(g⁻¹).val i j, hinv i j⟩
  val_inv := by
    ext i j
    by_cases hij : i=j <;> simpa [Matrix.mul_apply, Matrix.one_apply, hij] using! congrArg (fun M => M i j) g.val_inv
  inv_val := by
    ext i j
    by_cases hij : i=j <;> simpa [Matrix.mul_apply, Matrix.one_apply, hij] using! congrArg (fun M => M i j) g.inv_val

theorem matrixUnitSubringLift_map :
    Matrix.GeneralLinearGroup.map S.subtype (matrixUnitSubringLift S g hval hinv) = g := by
  apply Units.ext
  rfl

end VasiuICM
#print axioms VasiuICM.matrixUnitSubringLift_map

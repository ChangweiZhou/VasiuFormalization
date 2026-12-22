import RequestProject.Vasiu.MatrixDifferentialTraceKernel
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Idempotent-block identities for an arbitrary module-valued derivation.
No inverse of 2, field, characteristic, or product of differential values.
New adapter; focused verification recorded separately. -/
noncomputable section
universe v
namespace VasiuICM.MatrixDifferentialTrace
open scoped BigOperators
variable {K P M : Type*} [CommRing K] [CommRing P] [Algebra K P]
  [AddCommGroup M] [Module P M] [Module K M] [IsScalarTower K P M]
  {ι : Type v} [Fintype ι] [DecidableEq ι]

lemma tracePair_entryDerivative_scalar (D : Derivation K P M)
    (A : Matrix ι ι P) (a : P) :
    tracePair A (entryDerivative D (a • (1 : Matrix ι ι P))) =
      Matrix.trace A • D a := by
  unfold tracePair entryDerivative Matrix.trace
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Matrix.one_apply, hji]
  · simp

lemma tracePair_idempotent_derivative_zero (D : Derivation K P M)
    (E C : Matrix ι ι P) (hE : E * E = E) (hCE : C * E = E * C) :
    tracePair (E * C) (entryDerivative D E) = 0 := by
  have hright : (E * C) * E = E * C := by
    rw [mul_assoc, hCE, ← mul_assoc, hE]
  have hleft : E * (E * C) = E * C := by rw [← mul_assoc, hE]
  have h := tracePair_entryDerivative_mul D (E * C) E E
  rw [hE, hright, hleft] at h
  exact add_left_cancel (show
    tracePair (E * C) (entryDerivative D E) +
      tracePair (E * C) (entryDerivative D E) =
    tracePair (E * C) (entryDerivative D E) + 0 by simpa using! h.symm)

lemma tracePair_idempotent_scalar_block (D : Derivation K P M)
    (E C B : Matrix ι ι P) (a : P)
    (hE : E * E = E) (hCE : C * E = E * C)
    (hBE : B * E = E * B) (hEB : E * B = a • E) :
    tracePair (E * C) (entryDerivative D B) =
      Matrix.trace (E * C) • D a := by
  have hright : (E * C) * E = E * C := by
    rw [mul_assoc, hCE, ← mul_assoc, hE]
  have hleft : E * (E * C) = E * C := by rw [← mul_assoc, hE]
  have hBEC : B * (E * C) = a • (E * C) := by
    rw [← mul_assoc, hBE, hEB, Matrix.smul_mul]
  have hzero := tracePair_idempotent_derivative_zero D E C hE hCE
  have hscalar : E * B = (a • (1 : Matrix ι ι P)) * E := by
    simpa only [Matrix.smul_mul, one_mul] using! hEB
  calc
    tracePair (E * C) (entryDerivative D B) =
        tracePair (E * C) (entryDerivative D (E * B)) := by
      rw [tracePair_entryDerivative_mul, hright, hBEC,
        tracePair_smul_left, hzero, smul_zero, add_zero]
    _ = tracePair (E * C)
        (entryDerivative D ((a • (1 : Matrix ι ι P)) * E)) := by rw [hscalar]
    _ = Matrix.trace (E * C) • D a := by
      rw [tracePair_entryDerivative_mul, Matrix.mul_smul, mul_one, hleft,
        tracePair_smul_left, hzero, smul_zero, zero_add,
        tracePair_entryDerivative_scalar]

end VasiuICM.MatrixDifferentialTrace
#print axioms VasiuICM.MatrixDifferentialTrace.tracePair_entryDerivative_scalar
#print axioms VasiuICM.MatrixDifferentialTrace.tracePair_idempotent_derivative_zero
#print axioms VasiuICM.MatrixDifferentialTrace.tracePair_idempotent_scalar_block


import RequestProject.Vasiu.GL2AdjointGroup
import Mathlib.Data.ZMod.Basic

/-!
The scalar kernel of the actual adjoint representation over ZMod 3 consists
of the two scalar signs. This is only the residue calculation: the bridge
from an integral adelic lift to this residue representation remains separate.
-/

namespace VasiuICM.GL2Adjoint

/-- An actual GL₂ matrix with trivial adjoint action modulo three is ±I. -/
theorem modThree_eq_one_or_neg_one
    (g : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))
    (hg : representation (ZMod 3) g = 1) :
    g = 1 ∨ g = -1 := by
  obtain ⟨a, ha⟩ := representation_eq_one_scalar g hg
  have hcases : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = -1 := by decide
  rcases hcases a with h0 | h1 | hm
  · have hz : (g : Matrix (Fin 2) (Fin 2) (ZMod 3)) = 0 := by
      rw [ha, h0]
      ext i j
      simp [Matrix.scalar_apply]
    exact False.elim (Units.ne_zero g hz)
  · left
    apply Units.ext
    rw [ha, h1]
    ext i j
    by_cases hij : i = j <;> simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply, hij]
  · right
    apply Units.ext
    rw [ha, hm]
    ext i j
    by_cases hij : i = j <;> simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply, hij]

/-- Either the original residue or its global negative is principal modulo
three. No lifting of an arbitrary residue scalar is required. -/
theorem modThree_sign_correction
    (g : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))
    (hg : representation (ZMod 3) g = 1) :
    g = 1 ∨ -g = 1 := by
  rcases modThree_eq_one_or_neg_one g hg with h | h
  · exact Or.inl h
  · exact Or.inr (by rw [h, neg_neg])

end VasiuICM.GL2Adjoint

#print axioms VasiuICM.GL2Adjoint.modThree_eq_one_or_neg_one
#print axioms VasiuICM.GL2Adjoint.modThree_sign_correction

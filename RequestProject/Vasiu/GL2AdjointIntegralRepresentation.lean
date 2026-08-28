import RequestProject.Concrete.GeneralLinearIntegralCompactness
import RequestProject.Vasiu.GL2AdjointGroup

/-!
# Integrality of the adjoint representation of GL₂

If a matrix in `GL₂(A)` and its inverse have entries in the image of a
subring `O → A`, then the conjugation representation on `sl₂` and its inverse
have entries in the same image.  The proof works directly with matrix
multiplication and therefore applies to every integral coefficient ring used
by the modular Target-M levels.
-/

namespace VasiuICM
namespace GL2AdjointIntegral

open GeneralLinearCoordinate

universe u

variable {O A : Type u} [CommRing O] [CommRing A] [Algebra ℚ A]

set_option linter.unusedSectionVars false

theorem matrix_mul_entry_mem
    (ι : O →+* A) {M N : Matrix (Fin 2) (Fin 2) A}
    (hM : ∀ i j, M i j ∈ RingHom.range ι)
    (hN : ∀ i j, N i j ∈ RingHom.range ι)
    (i j : Fin 2) :
    (M * N) i j ∈ RingHom.range ι := by
  rw [Matrix.mul_apply]
  exact (RingHom.range ι).sum_mem fun r _ =>
    (RingHom.range ι).mul_mem (hM i r) (hN r j)

theorem sl2_basis_matrix_entry_mem
    (ι : O →+* A) (j : Fin 3) (r c : Fin 2) :
    (((GL2Adjoint.sl2CoordLinearEquiv A).symm (Pi.single j 1)).1 r c) ∈
      RingHom.range ι := by
  fin_cases j <;> fin_cases r <;> fin_cases c <;>
    simp [GL2Adjoint.sl2CoordLinearEquiv, Pi.single]

theorem representation_entry_mem
    (ι : O →+* A)
    (g : Matrix.GeneralLinearGroup (Fin 2) A)
    (hg : GeneralLinearIntegralCompactness.matrixIntegral ι g)
    (i j : Fin 3) :
    (GL2Adjoint.representation A g : Matrix (Fin 3) (Fin 3) A) i j ∈
      RingHom.range ι := by
  rw [GL2Adjoint.representation_apply_eq_coord]
  fin_cases i
  all_goals
    change
      (((g : Matrix (Fin 2) (Fin 2) A) *
          ((GL2Adjoint.sl2CoordLinearEquiv A).symm
            (Pi.single j 1)).1 *
          ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) A) :
            Matrix (Fin 2) (Fin 2) A)) _ _) ∈ RingHom.range ι
  all_goals
    exact matrix_mul_entry_mem ι
      (fun a b => matrix_mul_entry_mem ι hg.1
        (sl2_basis_matrix_entry_mem ι j) a b)
      hg.2 _ _

theorem representation_matrixIntegral
    (ι : O →+* A)
    (g : Matrix.GeneralLinearGroup (Fin 2) A)
    (hg : GeneralLinearIntegralCompactness.matrixIntegral ι g) :
    GeneralLinearIntegralCompactness.matrixIntegral ι
      (GL2Adjoint.representation A g) := by
  constructor
  · exact representation_entry_mem ι g hg
  · intro i j
    rw [← map_inv]
    exact representation_entry_mem ι g⁻¹
      (GeneralLinearIntegralCompactness.matrixIntegral_inv ι hg) i j

end GL2AdjointIntegral
end VasiuICM

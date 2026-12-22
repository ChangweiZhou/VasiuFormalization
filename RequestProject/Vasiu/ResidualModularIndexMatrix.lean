import RequestProject.Vasiu.DrinfeldMatrixPairIndex
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-! Two independent original index homomorphisms determine an invertible
residual change matrix from its ACTUAL column readbacks. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace VasiuICM.ResidualMatrixIndex
open DrinfeldMatrixIndex
variable {n : ℕ} [NeZero n]
variable {M : Type*} [Monoid M]

theorem indexHom_standard_columns (F : Multiplicative (ZMod n × ZMod n) →* M)
    (z : ZMod n × ZMod n) :
    F (Multiplicative.ofAdd z) =
      F (Multiplicative.ofAdd ((1:ZMod n),0)) ^ z.1.val *
      F (Multiplicative.ofAdd ((0:ZMod n),1)) ^ z.2.val := by
  simpa [pairMap_one,Matrix.one_apply] using!
    indexHom_pairMap F (1 : Matrix (Fin 2) (Fin 2) (ZMod n)) z

theorem indexHom_matrix_of_columns
    (F H : Multiplicative (ZMod n × ZMod n) →* M)
    (A : Matrix (Fin 2) (Fin 2) (ZMod n))
    (h0 : F (Multiplicative.ofAdd (A 0 0,A 1 0)) = H (Multiplicative.ofAdd (1,0)))
    (h1 : F (Multiplicative.ofAdd (A 0 1,A 1 1)) = H (Multiplicative.ofAdd (0,1)))
    (z : ZMod n × ZMod n) :
    F (Multiplicative.ofAdd (pairMap A z)) = H (Multiplicative.ofAdd z) := by
  rw [indexHom_pairMap,h0,h1]
  exact (indexHom_standard_columns H z).symm

theorem isUnit_matrix_of_indexHom_columns
    (F H : Multiplicative (ZMod n × ZMod n) →* M) (hH : Function.Injective H)
    (A : Matrix (Fin 2) (Fin 2) (ZMod n))
    (h0 : F (Multiplicative.ofAdd (A 0 0,A 1 0)) = H (Multiplicative.ofAdd (1,0)))
    (h1 : F (Multiplicative.ofAdd (A 0 1,A 1 1)) = H (Multiplicative.ofAdd (0,1))) :
    IsUnit A := by
  apply (Matrix.mulVec_surjective_iff_isUnit (A := A)).mp
  apply Finite.surjective_of_injective
  intro v w hvw
  have hp : pairMap A (v 0,v 1) = pairMap A (w 0,w 1) := by
    have h0' := congrFun hvw 0
    have h1' := congrFun hvw 1
    apply Prod.ext
    · simpa only [pairMap,Matrix.mulVec, dotProduct,Fin.sum_univ_two] using! h0'
    · simpa only [pairMap,Matrix.mulVec, dotProduct,Fin.sum_univ_two] using! h1'
  have hh : H (Multiplicative.ofAdd (v 0,v 1)) = H (Multiplicative.ofAdd (w 0,w 1)) := by
    rw [← indexHom_matrix_of_columns F H A h0 h1 (v 0,v 1),
      ← indexHom_matrix_of_columns F H A h0 h1 (w 0,w 1),hp]
  have he : (v 0,v 1) = (w 0,w 1) := congrArg Multiplicative.toAdd (hH hh)
  funext i
  fin_cases i
  · exact congrArg Prod.fst he
  · exact congrArg Prod.snd he

end VasiuICM.ResidualMatrixIndex
#print axioms VasiuICM.ResidualMatrixIndex.indexHom_matrix_of_columns
#print axioms VasiuICM.ResidualMatrixIndex.isUnit_matrix_of_indexHom_columns

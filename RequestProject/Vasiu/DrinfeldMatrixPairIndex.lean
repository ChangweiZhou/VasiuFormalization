import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-! The literal column action on the two Drinfeld indices, and its actual
permutation for an invertible matrix. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace VasiuICM.DrinfeldMatrixIndex
variable {R : Type*} [CommRing R]

def pairMap (A : Matrix (Fin 2) (Fin 2) R) (z : R × R) : R × R :=
  (A 0 0*z.1+A 0 1*z.2, A 1 0*z.1+A 1 1*z.2)

theorem pairMap_one (z : R × R) : pairMap (1 : Matrix (Fin 2) (Fin 2) R) z = z := by
  ext <;> simp [pairMap, Matrix.one_apply]

theorem pairMap_mul (A B : Matrix (Fin 2) (Fin 2) R) (z : R × R) :
    pairMap (A*B) z = pairMap A (pairMap B z) := by
  ext <;> simp [pairMap, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

def pairEquiv (A : Matrix.GeneralLinearGroup (Fin 2) R) : (R × R) ≃ (R × R) where
  toFun := pairMap A.val
  invFun := pairMap A.inv
  left_inv z := by rw [← pairMap_mul,A.inv_val,pairMap_one]
  right_inv z := by rw [← pairMap_mul,A.val_inv,pairMap_one]

theorem pairMap_eq_columns {n : ℕ} [NeZero n]
    (A : Matrix (Fin 2) (Fin 2) (ZMod n)) (z : ZMod n × ZMod n) :
    pairMap A z = z.1.val • (A 0 0,A 1 0) + z.2.val • (A 0 1,A 1 1) := by
  ext <;> simp [pairMap,nsmul_eq_mul,mul_comm]

theorem indexHom_pairMap {n : ℕ} [NeZero n] {M : Type*} [Monoid M]
    (F : Multiplicative (ZMod n × ZMod n) →* M)
    (A : Matrix (Fin 2) (Fin 2) (ZMod n)) (z : ZMod n × ZMod n) :
    F (Multiplicative.ofAdd (pairMap A z)) =
      F (Multiplicative.ofAdd (A 0 0,A 1 0)) ^ z.1.val *
      F (Multiplicative.ofAdd (A 0 1,A 1 1)) ^ z.2.val := by
  rw [pairMap_eq_columns, ofAdd_add, map_mul,
    ofAdd_nsmul, ofAdd_nsmul, map_pow, map_pow]

end VasiuICM.DrinfeldMatrixIndex
#print axioms VasiuICM.DrinfeldMatrixIndex.pairEquiv
#print axioms VasiuICM.DrinfeldMatrixIndex.indexHom_pairMap

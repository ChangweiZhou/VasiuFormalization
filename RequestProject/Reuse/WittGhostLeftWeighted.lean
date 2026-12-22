import RequestProject.Reuse.WittMultiplicationLeftWeighted
import Mathlib.RingTheory.WittVector.MulCoeff

noncomputable section
namespace VasiuICM
open MvPolynomial
variable (p : ℕ) [Fact p.Prime]
local notation "P" => MvPolynomial (Fin 2 × ℕ) ℤ

theorem wittGhost_leftWeightedHomogeneous (n : ℕ) (j : Fin 2) :
    IsWeightedHomogeneous (fun v : Fin 2 × ℕ => if v.1=0 then p^v.2 else 0)
      (rename (Prod.mk j) (wittPolynomial p ℤ n)) (if j=0 then p^n else 0) := by
  classical
  rw [wittPolynomial_eq_sum_C_mul_X_pow,map_sum]
  simp only [map_mul,map_pow,rename_C,rename_X]
  apply IsWeightedHomogeneous.sum
  intro i hi
  have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hh := (isWeightedHomogeneous_X (R := ℤ)
    (fun v : Fin 2 × ℕ => if v.1=0 then p^v.2 else 0) (j,i)).pow (p^(n-i))
  have he : p^(n-i)*p^i=p^n := by rw [← pow_add,Nat.sub_add_cancel hin]
  by_cases hj : j=0
  · simpa only [map_pow,hj,if_pos rfl,if_true,nsmul_eq_mul,Nat.cast_id,he] using! hh.C_mul ((p:ℤ)^i)
  · simpa only [map_pow,hj,if_false,nsmul_eq_mul,Nat.cast_id,mul_zero] using! hh.C_mul ((p:ℤ)^i)
end VasiuICM

import RequestProject.Reuse.PolynomialDerivativeAtZeroPower
import RequestProject.Reuse.WittAdditionPolynomialRecursion

noncomputable section
namespace VasiuICM
open MvPolynomial
variable (p : ℕ) [Fact p.Prime]
local notation "P" => MvPolynomial (Fin 2 × ℕ) ℤ

theorem wittAddition_constantCoeff_zero (n : ℕ) :
    constantCoeff (WittVector.wittAdd p n) = 0 := by
  exact constantCoeff_wittStructureInt p (X (0 : Fin 2) + X 1) (by simp) n

theorem wittAddition_derivative_at_zero (n : ℕ) (v : Fin 2 × ℕ) :
    constantCoeff (pderiv v (WittVector.wittAdd p n)) =
      constantCoeff (pderiv v ((X (0,n) : P) + X (1,n))) := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpow (i : ℕ) (hi : i < n) : 2 ≤ p^(n-i) := by
    have hni : 1 ≤ n-i := Nat.sub_pos_of_lt hi
    exact le_trans hp (le_self_pow₀ (le_trans (by decide : 1 ≤ 2) hp) (Nat.ne_of_gt hni))
  have hleft : constantCoeff (pderiv v
      (∑ i ∈ Finset.range n, C ((p:ℤ)^i) * WittVector.wittAdd p i ^ (p^(n-i)))) = 0 := by
    simp only [map_sum]
    apply Finset.sum_eq_zero
    intro i hi
    rw [pderiv_C_mul,map_mul,constantCoeff_C,
      polynomialDerivativeAtZero_power ℤ (Fin 2 × ℕ) v (WittVector.wittAdd p i)
        (wittAddition_constantCoeff_zero p i) _ (hpow i (Finset.mem_range.mp hi)),mul_zero]
  have hright (j : Fin 2) : constantCoeff (pderiv v
      (∑ i ∈ Finset.range n, C ((p:ℤ)^i) * (X (j,i) : P) ^ (p^(n-i)))) = 0 := by
    simp only [map_sum]
    apply Finset.sum_eq_zero
    intro i hi
    rw [pderiv_C_mul,map_mul,constantCoeff_C,
      polynomialDerivativeAtZero_power ℤ (Fin 2 × ℕ) v (X (j,i))
        (by simp) _ (hpow i (Finset.mem_range.mp hi)),mul_zero]
  have h := congrArg (fun f : P => constantCoeff (pderiv v f)) (wittAdditionPolynomial_sum p n)
  simp only [Finset.sum_range_succ,Nat.sub_self,pow_zero,pow_one,map_add,
    hleft,hright,pderiv_C_mul,map_mul,constantCoeff_C,zero_add] at h
  rw [← mul_add] at h
  have hpz : (p:ℤ)^n ≠ 0 := pow_ne_zero n (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  simpa only [map_add] using! (mul_left_cancel₀ hpz h)
end VasiuICM

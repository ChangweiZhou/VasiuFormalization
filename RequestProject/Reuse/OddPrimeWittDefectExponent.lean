import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace VasiuICM

theorem oddPrime_power_lower_bound (p : ℕ) (hp : 3 ≤ p) (d : ℕ) : 2*d+1 ≤ p^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ]
    calc 2*(d+1)+1 ≤ (2*d+1)*3 := by omega
         _ ≤ (2*d+1)*p := Nat.mul_le_mul_left _ hp
         _ ≤ p^d*p := Nat.mul_le_mul_right _ ih

theorem oddPrime_witt_defect_exponent (p : ℕ) (hp : 3 ≤ p) (n i : ℕ) (hi : i ≤ n) :
    2*n+1 ≤ i+(i+1)*p^(n-i) := by
  have hd := oddPrime_power_lower_bound p hp (n-i)
  have hm := Nat.mul_le_mul_left (i+1) hd
  have he : i+(n-i)=n := Nat.add_sub_of_le hi
  calc 2*n+1 ≤ i+(i+1)*(2*(n-i)+1) := by
         rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
         omega
       _ ≤ i+(i+1)*p^(n-i) := Nat.add_le_add_left hm i

end VasiuICM

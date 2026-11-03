import RequestProject.Reuse.WittMultiplicationRemainderSquareZero

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime]

theorem wittSquareZero_ghost_sum (A : Type*) [CommRing A]
    (J : Ideal A) (hJ : J^2 = ⊥) (x : WittVector p A)
    (hx : ∀ i, x.coeff i ∈ J) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), (p:A)^i * x.coeff i ^ (p^(n-i))) =
      (p:A)^n * x.coeff n := by
  have hz (i : ℕ) : (x.coeff i)^2 = 0 := by
    have h := Ideal.pow_mem_pow (hx i) 2
    rwa [hJ,Ideal.mem_bot] at h
  have hlow (i : ℕ) (hi : i < n) : x.coeff i ^ (p^(n-i)) = 0 := by
    apply pow_eq_zero_of_le _ (hz i)
    have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
    exact le_trans hp (le_self_pow₀ (le_trans (by decide : 1 ≤ 2) hp)
      (Nat.ne_of_gt (Nat.sub_pos_of_lt hi)))
  rw [Finset.sum_range_succ]
  have hs : (∑ i ∈ Finset.range n, (p:A)^i * x.coeff i ^ (p^(n-i))) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [hlow i (Finset.mem_range.mp hi),mul_zero]
  rw [hs,zero_add,Nat.sub_self,pow_zero,pow_one]
end VasiuICM

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace VasiuICM

theorem weightedMonomial_tail_bound {ι : Type*} (s : Finset ι) (d w v : ι → ℕ)
    (C N : ℕ) (hC : 0<C)
    (hv : ∀ j ∈ s, v j < N → w j ≤ C*v j)
    (hw : C*N ≤ ∑ j ∈ s, d j*w j) :
    N ≤ ∑ j ∈ s, d j*v j := by
  classical
  by_contra hn
  have hn' : (∑ j ∈ s, d j*v j) < N := Nat.lt_of_not_ge hn
  have hsum : (∑ j ∈ s, d j*w j) ≤ C*(∑ j ∈ s, d j*v j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    by_cases hd : d j=0
    · simp [hd]
    have hjv : v j < N := by
      apply lt_of_le_of_lt _ hn'
      calc v j = 1*v j := (one_mul _).symm
           _ ≤ d j*v j := Nat.mul_le_mul_right _ (Nat.one_le_iff_ne_zero.mpr hd)
           _ ≤ ∑ i ∈ s, d i*v i := Finset.single_le_sum (f := fun i => d i * v i) (fun i _ => Nat.zero_le _) hj
    have h := Nat.mul_le_mul_left (d j) (hv j hj hjv)
    simpa only [Nat.mul_left_comm, Nat.mul_assoc] using! h
  exact (Nat.not_lt_of_ge (hw.trans hsum)) (Nat.mul_lt_mul_of_pos_left hn' hC)

end VasiuICM

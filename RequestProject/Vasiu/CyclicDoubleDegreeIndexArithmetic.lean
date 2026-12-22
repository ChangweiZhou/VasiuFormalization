import Mathlib.Data.Nat.Basic

/-! Literal double degree lowering at the original finite indices. -/
namespace VasiuICM
 theorem cyclicDoubleDegree_index_quotient (d N i j : ℕ) [NeZero N]
    (hi : i=3*N) (hj : j=d*(3*(d*N))) : j/i=d*d := by
  have he : j=(d*d)*i := by rw [hj,hi]; ac_rfl
  rw [he]
  have hpos : 0 < i := by rw [hi]; exact Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (NeZero.ne N))
  simpa only [Nat.mul_comm] using! (Nat.mul_div_cancel_left (d*d) hpos)
end VasiuICM
#print axioms VasiuICM.cyclicDoubleDegree_index_quotient

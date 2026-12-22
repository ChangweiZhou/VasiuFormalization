import RequestProject.Crystalline.DrinfeldIndexArithmetic
import Mathlib.Tactic.Ring

/-! The exact target-label representatives (a,3b) inside source 3N indices.
Only the first coordinate is reduced modulo the cyclic kernel. These are not
the same-group lower-basis indices, which scale both coordinates. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
namespace VasiuICM.DrinfeldIndex
variable (N : ℕ) [NeZero N]

def cyclicTargetUpperIndex (z : ZMod N × ZMod N) : ZMod (3*N) × ZMod (3*N) :=
  ((z.1.val : ZMod (3*N)), lower (n := 3*N) z.2)

 theorem cyclicTargetUpperIndex_snd (z : ZMod N × ZMod N) :
    (cyclicTargetUpperIndex N z).2 = (3 : ZMod (3*N)) * (z.2.val : ZMod (3*N)) := by
  simp only [cyclicTargetUpperIndex, lower]
  have hd : 3 * N / N = 3 := by
    simpa only [Nat.mul_comm] using! (Nat.mul_div_cancel_left 3 (NeZero.pos N))
  rw [hd, Nat.cast_mul]
  simp only [Nat.cast_ofNat]

 theorem cyclicTargetUpperIndex_eq_of_kernel_difference
    (z w : ZMod N × ZMod N) (c : ZMod (3*N))
    (h : cyclicTargetUpperIndex N z - cyclicTargetUpperIndex N w =
      ((N : ZMod (3*N)) * c, 0)) : z = w := by
  have hdiv : N ∣ 3*N := dvd_mul_left N 3
  have hfirst := congrArg Prod.fst h
  have hsecond := congrArg Prod.snd h
  have hf := congrArg (ZMod.castHom hdiv (ZMod N)) hfirst
  have hz : z.1 - w.1 = 0 := by
    simpa [cyclicTargetUpperIndex, map_sub, map_mul] using! hf
  have hs : lower (n := 3*N) z.2 = lower (n := 3*N) w.2 := by
    exact sub_eq_zero.mp hsecond
  exact Prod.ext (sub_eq_zero.mp hz) (lower_injective hdiv hs)

 theorem exists_cyclicTargetUpperIndex (v : ZMod (3*N) × ZMod (3*N))
    (hv : (N : ZMod (3*N)) * v.2 = 0) :
    ∃ (z : ZMod N × ZMod N) (c : ZMod (3*N)),
      v - cyclicTargetUpperIndex N z = ((N : ZMod (3*N)) * c, 0) := by
  have hdiv : N ∣ 3*N := dvd_mul_left N 3
  obtain ⟨b, hb, _⟩ := (mul_eq_zero_iff_exists_lower hdiv v.2).mp hv
  let a : ZMod N := v.1.val
  refine ⟨(a,b), (v.1.val / N : ℕ), ?_⟩
  apply Prod.ext
  · change v.1 - (a.val : ZMod (3*N)) =
      (N : ZMod (3*N)) * ((v.1.val / N : ℕ) : ZMod (3*N))
    have ha : a.val = v.1.val % N := by
      dsimp only [a]
      exact ZMod.val_natCast N v.1.val
    rw [ha]
    have hh := congrArg (fun n : ℕ => (n : ZMod (3*N)))
      (Nat.mod_add_div v.1.val N)
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] at hh
    exact sub_eq_iff_eq_add.mpr (by simpa only [add_comm] using! hh.symm)
  · change v.2 - lower (n := 3*N) b = 0
    rw [hb, sub_self]

end VasiuICM.DrinfeldIndex
#print axioms VasiuICM.DrinfeldIndex.cyclicTargetUpperIndex_eq_of_kernel_difference
#print axioms VasiuICM.DrinfeldIndex.exists_cyclicTargetUpperIndex

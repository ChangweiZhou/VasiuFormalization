import RequestProject.Crystalline.DrinfeldIndexArithmetic
import Mathlib.Tactic.Ring

/-! Arbitrary-degree target representatives (a, d*b) inside source dN
indices. This parameterizes the checked degree-three arithmetic; no prime
hypothesis is used. Only the first coordinate is reduced modulo the cyclic
kernel, unlike same-group lowering which scales both coordinates. -/
namespace VasiuICM.DrinfeldIndex
variable (d N : ℕ) [NeZero d] [NeZero N]

def cyclicDegreeUpperIndex (z : ZMod N × ZMod N) : ZMod (d*N) × ZMod (d*N) :=
  ((z.1.val : ZMod (d*N)), lower (n := d*N) z.2)

 theorem cyclicDegreeUpperIndex_snd (z : ZMod N × ZMod N) :
    (cyclicDegreeUpperIndex d N z).2 = (d : ZMod (d*N)) * (z.2.val : ZMod (d*N)) := by
  simp only [cyclicDegreeUpperIndex, lower]
  have hd : d * N / N = d := by
    simpa only [Nat.mul_comm] using! (Nat.mul_div_cancel_left d (NeZero.pos N))
  rw [hd, Nat.cast_mul]

 theorem cyclicDegreeUpperIndex_eq_of_kernel_difference
    (z w : ZMod N × ZMod N) (c : ZMod (d*N))
    (h : cyclicDegreeUpperIndex d N z - cyclicDegreeUpperIndex d N w =
      ((N : ZMod (d*N)) * c, 0)) : z = w := by
  have hdiv : N ∣ d*N := dvd_mul_left N d
  have hfirst := congrArg Prod.fst h
  have hsecond := congrArg Prod.snd h
  have hf := congrArg (ZMod.castHom hdiv (ZMod N)) hfirst
  have hz : z.1 - w.1 = 0 := by
    simpa [cyclicDegreeUpperIndex, map_sub, map_mul] using! hf
  have hs : lower (n := d*N) z.2 = lower (n := d*N) w.2 := by
    exact sub_eq_zero.mp hsecond
  exact Prod.ext (sub_eq_zero.mp hz) (lower_injective hdiv hs)

 theorem exists_cyclicDegreeUpperIndex (v : ZMod (d*N) × ZMod (d*N))
    (hv : (N : ZMod (d*N)) * v.2 = 0) :
    ∃ (z : ZMod N × ZMod N) (c : ZMod (d*N)),
      v - cyclicDegreeUpperIndex d N z = ((N : ZMod (d*N)) * c, 0) := by
  have hdiv : N ∣ d*N := dvd_mul_left N d
  obtain ⟨b, hb, _⟩ := (mul_eq_zero_iff_exists_lower hdiv v.2).mp hv
  let a : ZMod N := v.1.val
  refine ⟨(a,b), (v.1.val / N : ℕ), ?_⟩
  apply Prod.ext
  · change v.1 - (a.val : ZMod (d*N)) =
      (N : ZMod (d*N)) * ((v.1.val / N : ℕ) : ZMod (d*N))
    have ha : a.val = v.1.val % N := by
      dsimp only [a]
      exact ZMod.val_natCast N v.1.val
    rw [ha]
    have hh := congrArg (fun n : ℕ => (n : ZMod (d*N)))
      (Nat.mod_add_div v.1.val N)
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] at hh
    exact sub_eq_iff_eq_add.mpr (by simpa only [add_comm] using! hh.symm)
  · change v.2 - lower (n := d*N) b = 0
    rw [hb, sub_self]

end VasiuICM.DrinfeldIndex
#print axioms VasiuICM.DrinfeldIndex.cyclicDegreeUpperIndex_eq_of_kernel_difference
#print axioms VasiuICM.DrinfeldIndex.exists_cyclicDegreeUpperIndex

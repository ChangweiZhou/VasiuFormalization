import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-! Exact coefficient bookkeeping for an arbitrary middle matrix. Changing
its integral lifts changes the second kernel generator only by a produced
multiple of the first; it need not leave that generator literally equal. -/
namespace VasiuICM

def middleCyclicCoefficientFirst (e m : ℕ) : ZMod (e*m) × ZMod (e*m) := (m,0)
def middleCyclicCoefficientSecond (e m s : ℕ) (a b : ℤ) : ZMod (e*m) × ZMod (e*m) :=
  (((s : ℤ)*a : ℤ), ((s : ℤ)*(e : ℤ)*b : ℤ))

theorem middleCyclicCoefficientSecond_shift (e m s : ℕ) (a b a' b' k l : ℤ)
    (ha : a' = a + (m : ℤ)*k) (hb : b' = b + (m : ℤ)*l) :
    middleCyclicCoefficientSecond e m s a' b' =
      middleCyclicCoefficientSecond e m s a b + ((s : ℤ)*k) • middleCyclicCoefficientFirst e m := by
  have hem : (e : ZMod (e*m)) * (m : ZMod (e*m)) = 0 := by
    rw [← Nat.cast_mul, ZMod.natCast_self]
  apply Prod.ext
  · change (((s : ℤ)*a' : ℤ) : ZMod (e*m)) =
      (((s : ℤ)*a : ℤ) : ZMod (e*m)) + ((s : ℤ)*k) • (m : ZMod (e*m))
    simp only [ha,Int.cast_mul,Int.cast_add,Int.cast_natCast,zsmul_eq_mul]
    ring
  · simp only [middleCyclicCoefficientSecond,middleCyclicCoefficientFirst,
      Prod.snd_add,Prod.smul_snd,hb,Int.cast_mul,Int.cast_add,Int.cast_natCast,smul_zero,add_zero]
    calc
      _ = (s : ZMod (e*m)) * e * b + ((s : ZMod (e*m)) * l) * ((e : ZMod (e*m))*m) := by ring
      _ = _ := by rw [hem,mul_zero,add_zero]

theorem middleCyclicCoefficientSecond_exists_shift (e m s : ℕ) (a b a' b' : ℤ)
    (ha : (a : ZMod m) = (a' : ZMod m)) (hb : (b : ZMod m) = (b' : ZMod m)) :
    ∃ k : ℤ, middleCyclicCoefficientSecond e m s a' b' =
      middleCyclicCoefficientSecond e m s a b + ((s : ℤ)*k) • middleCyclicCoefficientFirst e m := by
  obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub a a' m).mp ha
  obtain ⟨l,hl⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub b b' m).mp hb
  refine ⟨k,middleCyclicCoefficientSecond_shift e m s a b a' b' k l ?_ ?_⟩
  · exact (sub_eq_iff_eq_add.mp hk).trans (add_comm _ _)
  · exact (sub_eq_iff_eq_add.mp hl).trans (add_comm _ _)

end VasiuICM
#print axioms VasiuICM.middleCyclicCoefficientSecond_shift
#print axioms VasiuICM.middleCyclicCoefficientSecond_exists_shift

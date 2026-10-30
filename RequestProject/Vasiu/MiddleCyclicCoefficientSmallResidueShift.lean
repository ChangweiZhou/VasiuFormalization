import RequestProject.Vasiu.MiddleCyclicCoefficientLiftShift

/-! With m=s*d the middle subgroup is controlled by its column modulo d.
Changing a by d*k shifts the second generator by k times the first; the b
change vanishes modulo e*m. No scalar is cancelled in the residue ring. -/
namespace VasiuICM

theorem middleCyclicCoefficientSecond_small_shift (e m s d : ℕ) (hms : m=s*d)
    (a b a' b' k l : ℤ)
    (ha : a' = a + (d : ℤ)*k) (hb : b' = b + (d : ℤ)*l) :
    middleCyclicCoefficientSecond e m s a' b' =
      middleCyclicCoefficientSecond e m s a b + k • middleCyclicCoefficientFirst e m := by
  subst m
  have hem : (e : ZMod (e*(s*d))) * ((s : ZMod (e*(s*d)))*d) = 0 := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_self]
  apply Prod.ext
  · change (((s : ℤ)*a' : ℤ) : ZMod (e*(s*d))) =
      (((s : ℤ)*a : ℤ) : ZMod (e*(s*d))) + k • ((s*d : ℕ) : ZMod (e*(s*d)))
    simp only [ha,Int.cast_mul,Int.cast_add,Int.cast_natCast,zsmul_eq_mul,Nat.cast_mul]
    ring
  · simp only [middleCyclicCoefficientSecond,middleCyclicCoefficientFirst,
      Prod.snd_add,Prod.smul_snd,hb,Int.cast_mul,Int.cast_add,Int.cast_natCast,smul_zero,add_zero]
    calc
      _ = (s : ZMod (e*(s*d))) * e * b + (l : ZMod (e*(s*d))) *
        ((e : ZMod (e*(s*d))) * ((s : ZMod (e*(s*d)))*d)) := by ring
      _ = _ := by rw [hem,mul_zero,add_zero]

theorem middleCyclicCoefficientSecond_exists_small_shift (e m s d : ℕ) (hms : m=s*d)
    (a b a' b' : ℤ)
    (ha : (a : ZMod d) = (a' : ZMod d)) (hb : (b : ZMod d) = (b' : ZMod d)) :
    ∃ k : ℤ, middleCyclicCoefficientSecond e m s a' b' =
      middleCyclicCoefficientSecond e m s a b + k • middleCyclicCoefficientFirst e m := by
  obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub a a' d).mp ha
  obtain ⟨l,hl⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub b b' d).mp hb
  refine ⟨k,middleCyclicCoefficientSecond_small_shift e m s d hms a b a' b' k l ?_ ?_⟩
  · exact (sub_eq_iff_eq_add.mp hk).trans (add_comm _ _)
  · exact (sub_eq_iff_eq_add.mp hl).trans (add_comm _ _)

end VasiuICM
#print axioms VasiuICM.middleCyclicCoefficientSecond_small_shift
#print axioms VasiuICM.middleCyclicCoefficientSecond_exists_small_shift

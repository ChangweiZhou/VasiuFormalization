import Mathlib.Algebra.GroupWithZero.WithZero
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Group.Nat.Defs

/-! Terminal arithmetic for a native discrete valuation. This file proves
only the scalar implication from produced roots; it does not assume or
construct an elliptic isogeny tower. Signed valuation exponents are retained. -/
namespace VasiuICM

 theorem integer_eq_zero_of_all_threePower_dvd (m : ℤ)
    (h : ∀ n : ℕ, ((3^n : ℕ) : ℤ) ∣ m) : m = 0 := by
  have hg : ∀ n : ℕ, n < 3^n := by
    intro n
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h m.natAbs)
  simpa only [Int.natAbs_natCast] using! hg m.natAbs

 theorem nativeValue_exponent_dvd_of_threePower_root
    (v : WithZero (Multiplicative ℤ)) (hv : v ≠ 0) (n : ℕ)
    (h : ∃ w : WithZero (Multiplicative ℤ), v = w^(3^n)) :
    ((3^n : ℕ) : ℤ) ∣ Multiplicative.toAdd (v.unzero hv) := by
  obtain ⟨w,hw⟩ := h
  have hn : ∀ k : ℕ, (3 : ℕ)^k ≠ 0 := by
    intro k
    induction k with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  have hw0 : w ≠ 0 := by
    intro hz
    rw [hz, zero_pow (hn n)] at hw
    exact hv hw
  have he : v.unzero hv = (w.unzero hw0)^(3^n) := by
    apply WithZero.coe_injective
    simpa only [WithZero.coe_pow, WithZero.coe_unzero] using! hw
  refine ⟨Multiplicative.toAdd (w.unzero hw0), ?_⟩
  have hi := congrArg Multiplicative.toAdd he
  simpa only [toAdd_pow, nsmul_eq_mul] using! hi

 theorem nativeValue_eq_one_of_all_threePower_roots
    (v : WithZero (Multiplicative ℤ)) (hv : v ≠ 0)
    (hroots : ∀ n : ℕ, ∃ w : WithZero (Multiplicative ℤ), v = w^(3^n)) :
    v = 1 := by
  have hm : Multiplicative.toAdd (v.unzero hv) = 0 :=
    integer_eq_zero_of_all_threePower_dvd _
      (fun n => nativeValue_exponent_dvd_of_threePower_root v hv n (hroots n))
  have he : v.unzero hv = 1 := Multiplicative.toAdd.injective hm
  have hc := congrArg (fun x : Multiplicative ℤ => (x : WithZero (Multiplicative ℤ))) he
  simpa only [WithZero.coe_unzero, WithZero.coe_one] using! hc

end VasiuICM
#print axioms VasiuICM.integer_eq_zero_of_all_threePower_dvd
#print axioms VasiuICM.nativeValue_exponent_dvd_of_threePower_root
#print axioms VasiuICM.nativeValue_eq_one_of_all_threePower_roots

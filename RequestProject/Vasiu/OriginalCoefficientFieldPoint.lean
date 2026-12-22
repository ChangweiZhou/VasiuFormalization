import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
namespace VasiuICM
open Polynomial

theorem exists_levelThree_coefficient_fieldPoint (K : Type*) [Field K] [IsAlgClosed K]
    (h3 : (3 : K) ≠ 0) :
    ∃ b c : K, b ^ 3 - (b + c) ^ 3 = 0 ∧
      IsUnit (c * (-3*c^2-b-3*b*c) *
        ((3*c-1)^3-27*(-3*c^2-b-3*b*c))) := by
  let q : K[X] := C 3 * X ^ 2 + C 3 * X + C 1
  have hdeg : q.degree ≠ 0 := by
    rw [show q.degree = 2 from degree_quadratic h3]
    norm_num
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root q hdeg
  have ha' : 3*a^2 + 3*a + 1 = 0 := by
    simpa only [q, IsRoot, eval_add, eval_mul, eval_pow, eval_C, eval_X] using! ha
  have ha0 : a ≠ 0 := by
    intro h; subst a; simp at ha'
  let u : K[X] := -3 * X^2 - C a * X - 3 * C a * X^2
  let d : K[X] := (3*X-1)^3 - 27*u
  have hu : u ≠ 0 := by
    intro h
    have hc := congrArg (fun f : K[X] => f.coeff 1) h
    have : -a = 0 := by simpa [u, coeff_mul_X_pow'] using! hc
    exact ha0 (neg_eq_zero.mp this)
  have hd : d ≠ 0 := by
    intro h
    have hc := congrArg (fun f : K[X] => f.eval 0) h
    have : (-1 : K) = 0 := by simpa [d,u] using! hc
    exact neg_ne_zero.mpr one_ne_zero this
  have hn : (X * u * d : K[X]) ≠ 0 := mul_ne_zero (mul_ne_zero X_ne_zero hu) hd
  have hex : ∃ c : K, (X*u*d).eval c ≠ 0 := by
    by_contra h
    apply hn
    apply Polynomial.zero_of_eval_zero
    intro c
    exact Classical.not_not.mp (fun hc => h ⟨c,hc⟩)
  obtain ⟨c,hc⟩ := hex
  refine ⟨a*c,c,?_,?_⟩
  · linear_combination -(c^3)*ha'
  · apply isUnit_iff_ne_zero.mpr
    simpa only [u,d, eval_mul, eval_sub, eval_neg, eval_pow, eval_ofNat, eval_C, eval_X, eval_one, pow_two, mul_assoc] using! hc

end VasiuICM
#print axioms VasiuICM.exists_levelThree_coefficient_fieldPoint

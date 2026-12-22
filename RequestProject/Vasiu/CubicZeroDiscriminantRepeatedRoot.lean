import Mathlib.Algebra.CubicDiscriminant
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.Push

/-! A native split cubic with nonzero leading coefficient and zero
native discriminant has a common root with its derivative in every characteristic. -/
noncomputable section
universe u
open Polynomial
namespace VasiuICM
variable {K : Type u} [Field K] [IsAlgClosed K]

theorem cubic_exists_root_derivative_of_discr_zero
    (P : Cubic K) (ha : P.a ≠ 0) (hd : P.discr = 0) :
    ∃ r : K, P.toPoly.eval r = 0 ∧ P.toPoly.derivative.eval r = 0 := by
  have hm : Cubic.map (RingHom.id K) P = P := by cases P; rfl
  have hs : (P.toPoly.map (RingHom.id K)).Splits := IsAlgClosed.splits _
  obtain ⟨x,y,z,hroots⟩ := (Cubic.splits_iff_roots_eq_three ha).mp hs
  have hp : P.toPoly = C P.a * (X-C x) * (X-C y) * (X-C z) := by
    simpa only [hm,RingHom.id_apply] using! Cubic.eq_prod_three_roots ha hroots
  have heq : x = y ∨ x = z ∨ y = z := by
    by_contra h
    push_neg at h
    have hn : P.discr ≠ 0 := (Cubic.discr_ne_zero_iff_roots_ne ha hroots).mpr h
    exact hn hd
  rcases heq with hxy | hxz | hyz
  · refine ⟨x,?_,?_⟩ <;> rw [hp] <;>
      simp [hxy,Polynomial.derivative_mul]
  · refine ⟨x,?_,?_⟩ <;> rw [hp] <;>
      simp [hxz,Polynomial.derivative_mul]
  · refine ⟨y,?_,?_⟩ <;> rw [hp] <;>
      simp [hyz,Polynomial.derivative_mul]

end VasiuICM
#print axioms VasiuICM.cubic_exists_root_derivative_of_discr_zero

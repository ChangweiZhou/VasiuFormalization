import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Explicit nonempty geometric fibres of the original coordinate presentation.
Only 3 is required to be nonzero: c=-1/3, b is a root of a monic quadratic. -/
noncomputable section
namespace VasiuICM.StandardModularIntegralLevelThree
variable {K : Type} [Field K]

theorem specialFibre_coordinate_relation (h3 : (3 : K) ≠ 0) (b : K)
    (hb : b^2 - (3 : K)⁻¹*b + ((3 : K)⁻¹)^3 = 0) :
    b^3 = (b + -(3 : K)⁻¹)^3 := by
  apply sub_eq_zero.mp
  calc
    b^3 - (b + -(3 : K)⁻¹)^3 = b^2 - (3 : K)⁻¹*b + ((3 : K)⁻¹)^3 := by
      field_simp [h3]
      <;> ring
    _ = 0 := hb

theorem specialFibre_coordinate_denominator (h3 : (3 : K) ≠ 0) (b : K) :
    (-(3 : K)⁻¹) * (-3 * (-(3 : K)⁻¹)^2 - b - 3*b*(-(3 : K)⁻¹)) *
      ((3*(-(3 : K)⁻¹)-1)^3 - 27*(-3*(-(3 : K)⁻¹)^2-b-3*b*(-(3 : K)⁻¹))) =
        ((3 : K)⁻¹)^2 := by
  field_simp [h3]
  <;> ring

 theorem exists_specialFibre_coordinate_root [IsAlgClosed K] :
    ∃ b : K, b^2 - (3 : K)⁻¹*b + ((3 : K)⁻¹)^3 = 0 := by
  let q : Polynomial K := Polynomial.X^2 - Polynomial.C ((3 : K)⁻¹)*Polynomial.X +
    Polynomial.C (((3 : K)⁻¹)^3)
  have hq : q.degree = 2 := by
    dsimp only [q]
    compute_degree
    all_goals first | exact one_ne_zero | decide
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_root q (by rw [hq]; decide)
  refine ⟨b,?_⟩
  simpa only [Polynomial.IsRoot,q,Polynomial.eval_add,Polynomial.eval_sub,
    Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C] using hb

end VasiuICM.StandardModularIntegralLevelThree
#print axioms VasiuICM.StandardModularIntegralLevelThree.specialFibre_coordinate_relation
#print axioms VasiuICM.StandardModularIntegralLevelThree.specialFibre_coordinate_denominator
#print axioms VasiuICM.StandardModularIntegralLevelThree.exists_specialFibre_coordinate_root

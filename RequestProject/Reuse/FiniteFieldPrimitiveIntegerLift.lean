import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Perfect
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Polynomial.Lifts

noncomputable section
namespace VasiuICM
open Polynomial
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [Finite k]

/-- Produce a primitive residue element and a monic integer lift of its separable minimal polynomial. -/
theorem finiteField_primitive_integerLift :
    letI : Algebra (ZMod p) k := ZMod.algebra k p
    ∃ α : k, ∃ F : ℤ[X],
      IntermediateField.adjoin (ZMod p) {α} = ⊤ ∧
      F.map (Int.castRingHom (ZMod p)) = minpoly (ZMod p) α ∧ F.Monic ∧
      Polynomial.aeval α (minpoly (ZMod p) α) = 0 ∧
      Polynomial.aeval α (minpoly (ZMod p) α).derivative ≠ 0 := by
  letI : Algebra (ZMod p) k := ZMod.algebra k p
  obtain ⟨α, hα⟩ := Field.exists_primitive_element_of_finite_top (ZMod p) k
  have hint : IsIntegral (ZMod p) α := Algebra.IsIntegral.isIntegral α
  have hlift : minpoly (ZMod p) α ∈ Polynomial.lifts (Int.castRingHom (ZMod p)) :=
    (Polynomial.mem_lifts (f := Int.castRingHom (ZMod p)) _).mpr
      (Polynomial.map_surjective _ ZMod.intCast_surjective _)
  obtain ⟨F, hF, _, hmonic⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift (minpoly.monic hint)
  refine ⟨α, F, hα, hF, hmonic, minpoly.aeval _ _, ?_⟩
  exact (PerfectField.separable_of_irreducible (minpoly.irreducible hint)).aeval_derivative_ne_zero (minpoly.aeval _ _)
end VasiuICM
#print axioms VasiuICM.finiteField_primitive_integerLift

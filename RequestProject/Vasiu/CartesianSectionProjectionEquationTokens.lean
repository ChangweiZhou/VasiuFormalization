import Mathlib.CategoryTheory.Category.Basic

/-! Forward-only Cartesian projection arithmetic: no inverse isomorphism. -/
universe v u
namespace CategoryTheory
variable {C : Type u} [Category.{v} C] {X Y T Z : C}

theorem section_projection_of_forward_equations
    (s : T ⟶ Y) (a : T ⟶ X) (b : X ⟶ Y) (r : X ⟶ Z) (p : Y ⟶ Z)
    (t t' : T ⟶ Z) (hs : s = a ≫ b) (hb : b ≫ p = r)
    (ha : a ≫ r = t') (ht : t' = t) : s ≫ p = t := by
  rw [hs,Category.assoc,hb,ha,ht]

end CategoryTheory
#print axioms CategoryTheory.section_projection_of_forward_equations

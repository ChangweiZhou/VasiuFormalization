import Mathlib.CategoryTheory.EpiMono

/-! Descend multiplication compatibility across an actual epimorphism. -/
universe v u
namespace CategoryTheory
variable {C : Type u} [Category.{v} C] {X Y Z : C}

theorem projection_intertwine_of_epi (b : X ⟶ Y) [Epi b]
    (m : X ⟶ X) (n : Y ⟶ Y) (q : Z ⟶ Z)
    (r : X ⟶ Z) (p : Y ⟶ Z)
    (hb : b ≫ p = r) (hm : m ≫ b = b ≫ n) (hr : m ≫ r = r ≫ q) :
    n ≫ p = p ≫ q := by
  apply (cancel_epi b).mp
  calc
    b ≫ (n ≫ p) = (m ≫ b) ≫ p := by rw [hm,Category.assoc]
    _ = m ≫ r := by rw [Category.assoc,hb]
    _ = r ≫ q := hr
    _ = b ≫ (p ≫ q) := by rw [← hb,Category.assoc]

end CategoryTheory
#print axioms CategoryTheory.projection_intertwine_of_epi

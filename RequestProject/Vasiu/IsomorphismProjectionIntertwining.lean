import Mathlib.CategoryTheory.Iso

/-! Pure category cancellation/intertwining, opaque at concrete geometric uses. -/
universe v u
namespace CategoryTheory
variable {C : Type u} [Category.{v} C] {X Y T Z : C}

theorem iso_projection_cancel (e : X ≅ Y) (a : T ⟶ X) (r : X ⟶ Z) :
    (a ≫ e.hom) ≫ (e.inv ≫ r) = a ≫ r := by
  simp only [Category.assoc,Iso.hom_inv_id_assoc]

theorem iso_projection_intertwine (e : X ≅ Y) (a : T ⟶ X) (r : X ⟶ Z)
    (m : X ⟶ X) (n : Y ⟶ Y) (h : m ≫ e.hom = e.hom ≫ n) :
    ((a ≫ e.hom) ≫ n) ≫ (e.inv ≫ r) = (a ≫ m) ≫ r := by
  calc
    _ = a ≫ (e.hom ≫ n) ≫ e.inv ≫ r := by simp only [Category.assoc]
    _ = a ≫ (m ≫ e.hom) ≫ e.inv ≫ r := by rw [← h]
    _ = _ := by simp only [Category.assoc,Iso.hom_inv_id_assoc]

end CategoryTheory
#print axioms CategoryTheory.iso_projection_cancel
#print axioms CategoryTheory.iso_projection_intertwine

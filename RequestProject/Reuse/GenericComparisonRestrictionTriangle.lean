import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
set_option autoImplicit false
universe u v
open CategoryTheory CategoryTheory.Limits
namespace VasiuICM
variable {C : Type u} [Category.{v} C]
theorem genericComparisonRestrictionTriangle {N L B Q X Y : C}
    (E : N ≅ L) (e : L ≅ B) (D : Q ≅ B)
    (n : N ⟶ X) (q : Q ⟶ Y) (F : X ⟶ Y) (k : B ⟶ X) (d : B ⟶ Y)
    (hk : k = e.inv ≫ E.inv ≫ n)
    (hf : n ≫ F = (E ≪≫ e ≪≫ D.symm).hom ≫ q)
    (hd : D.inv ≫ q = d) : k ≫ F = d := by
  rw [hk]
  simp only [Category.assoc, hf, Iso.trans_hom, Iso.symm_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  exact hd
end VasiuICM

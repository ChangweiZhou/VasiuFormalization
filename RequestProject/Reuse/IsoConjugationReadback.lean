import Mathlib.CategoryTheory.Iso

/-! Small abstract readback cancellation before substitution of actual scheme terms. -/
set_option autoImplicit false
universe v u
namespace CategoryTheory
variable {C : Type u} [Category.{v} C] {X₁ X₂ Y₁ Y₂ Z : C}

theorem conjugatedIso_hom_readback
    (l : X₁ ≅ Y₁) (e : X₁ ≅ X₂) (r : X₂ ≅ Y₂)
    (q₁ : Z ⟶ X₁) (q₂ : Z ⟶ X₂) (h : q₁ ≫ e.hom = q₂) :
    (q₁ ≫ l.hom) ≫ (l.symm ≪≫ e ≪≫ r).hom = q₂ ≫ r.hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
  simpa only [Category.assoc] using! congrArg (fun f => f ≫ r.hom) h

theorem iso_inv_readback_of_hom
    (e : Y₁ ≅ Y₂) (q₁ : Z ⟶ Y₁) (q₂ : Z ⟶ Y₂)
    (h : q₁ ≫ e.hom = q₂) : q₂ ≫ e.inv = q₁ := by
  calc
    q₂ ≫ e.inv = (q₁ ≫ e.hom) ≫ e.inv := congrArg (fun f => f ≫ e.inv) h.symm
    _ = q₁ := by simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
end CategoryTheory
#print axioms CategoryTheory.conjugatedIso_hom_readback
#print axioms CategoryTheory.iso_inv_readback_of_hom

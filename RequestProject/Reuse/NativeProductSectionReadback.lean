import RequestProject.Reuse.NativeGlobalSpecMorphism
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
variable {B : CommRingCat} {Z P D : Scheme}
variable (j : Z ⟶ Spec B) (J : Z ≅ P) (f : P ⟶ D) (h : Γ(D,⊤) ⟶ B)
theorem nativeProductSectionReadback
    (w : J.hom ≫ f ≫ D.toSpecΓ = j ≫ Spec.map h) :
    h ≫ (Scheme.ΓSpecIso B).inv ≫ j.appTop ≫ J.inv.appTop = f.appTop := by
  have hw := congrArg (fun k => k.appTop) w
  change D.toSpecΓ.appTop ≫ f.appTop ≫ J.hom.appTop = (Spec.map h).appTop ≫ j.appTop at hw
  rw [Scheme.toSpecΓ_appTop] at hw
  rw [Scheme.ΓSpecIso_inv_naturality_assoc]
  rw [← reassoc_of% hw]
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hi : J.hom.appTop ≫ J.inv.appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop, J.inv_hom_id]
    rfl
  rw [Category.assoc, hi, Category.comp_id]
end VasiuICM
#print axioms VasiuICM.nativeProductSectionReadback

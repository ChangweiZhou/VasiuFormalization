import Mathlib.CategoryTheory.NatIso

/-! Postcomposition of compatible arrows with prescribed presentations. -/

set_option autoImplicit false
universe u₁ u₂ v₁ v₂
open CategoryTheory

namespace VasiuICM.CategoricalRefinement

/-- Normalize inverse natural-isomorphism components before specialization. -/
theorem postcompose_symm_components_hom
    {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D]
    {P Q S : C ⥤ D} (p : P ≅ Q) (q : Q ≅ S) (M : C)
    {X : D} (e : X ≅ S.obj M) :
    (e ≪≫ q.symm.app M ≪≫ p.symm.app M).hom =
      e.hom ≫ (p.app M ≪≫ q.app M).inv := by
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.app_hom, Iso.app_inv,
    Iso.symm_hom, Category.assoc]

/-- Two compatible arrows compose, retaining the specified composite arrows. -/
theorem postcompose_compatible_presented
    {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D)
    {A B E : C} {A' B' E' : D}
    (f : A ⟶ B) (f' : A' ⟶ B')
    (q : B ⟶ E) (q' : B' ⟶ E')
    (p : A ⟶ E) (p' : A' ⟶ E')
    (s : F.obj A ⟶ A') (t : F.obj B ⟶ B') (v : F.obj E ⟶ E')
    (hf : s ≫ f' = F.map f ≫ t)
    (hq : F.map q ≫ v = t ≫ q')
    (hp : p = f ≫ q) (hp' : p' = f' ≫ q') :
    s ≫ p' = F.map p ≫ v := by
  calc
    s ≫ p' = (s ≫ f') ≫ q' := by rw [hp', Category.assoc]
    _ = (F.map f ≫ t) ≫ q' := by rw [hf]
    _ = (F.map f ≫ F.map q) ≫ v := by
      rw [Category.assoc, ← hq, ← Category.assoc]
    _ = F.map p ≫ v := by rw [← F.map_comp, ← hp]

end VasiuICM.CategoricalRefinement

#print axioms VasiuICM.CategoricalRefinement.postcompose_symm_components_hom
#print axioms VasiuICM.CategoricalRefinement.postcompose_compatible_presented

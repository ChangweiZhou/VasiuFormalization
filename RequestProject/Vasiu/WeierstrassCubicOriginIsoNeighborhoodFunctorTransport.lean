import Mathlib.CategoryTheory.NatIso

/-! A categorical transport calculation for evaluating compatible comparisons. -/

set_option autoImplicit false
universe u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄
open CategoryTheory

namespace VasiuICM.CategoricalRefinement

theorem evaluated_transport
    {D : Type u₁} [Category.{v₁} D]
    {E : Type u₂} [Category.{v₂} E]
    {K : Type u₃} [Category.{v₃} K]
    {L : Type u₄} [Category.{v₄} L]
    (T : D ⥤ E) (F : E ⥤ L) (H : D ⥤ K) (J : K ⥤ L)
    (e : T ⋙ F ⟶ H ⋙ J)
    {X Y : D} {X' Y' : E}
    (P : T.obj X ≅ X') (Q : T.obj Y ≅ Y')
    (f : X ⟶ Y) (f' : X' ⟶ Y')
    (h : P.hom ≫ f' = T.map f ≫ Q.hom) :
    F.map f' ≫ (F.map Q.inv ≫ e.app Y) =
      (F.map P.inv ≫ e.app X) ≫ J.map (H.map f) := by
  have hi : f' ≫ Q.inv = P.inv ≫ T.map f := by
    apply P.eq_inv_comp.mpr
    rw [← Category.assoc, h, Category.assoc, Q.hom_inv_id, Category.comp_id]
  have hn : F.map (T.map f) ≫ e.app Y = e.app X ≫ J.map (H.map f) := by
    simpa only [CategoryTheory.Functor.comp_map] using! e.naturality f
  calc
    F.map f' ≫ (F.map Q.inv ≫ e.app Y) =
        F.map (f' ≫ Q.inv) ≫ e.app Y := by
      rw [F.map_comp, Category.assoc]
    _ = F.map (P.inv ≫ T.map f) ≫ e.app Y := by rw [hi]
    _ = F.map P.inv ≫ (F.map (T.map f) ≫ e.app Y) := by
      rw [F.map_comp, Category.assoc]
    _ = F.map P.inv ≫ (e.app X ≫ J.map (H.map f)) := by rw [hn]
    _ = (F.map P.inv ≫ e.app X) ≫ J.map (H.map f) :=
      (Category.assoc _ _ _).symm

end VasiuICM.CategoricalRefinement

#print axioms VasiuICM.CategoricalRefinement.evaluated_transport

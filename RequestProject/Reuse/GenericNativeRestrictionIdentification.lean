import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
set_option autoImplicit false
universe u v
open CategoryTheory CategoryTheory.Limits
namespace VasiuICM
variable {C : Type u} [Category.{v} C] [HasPullbacks C]
theorem genericNativeRestrictionIdentification {Z V F P K Q : C}
    (p : Z ⟶ V) (b : F ⟶ V) (ia : P ⟶ Z)
    {L : C} (E : pullback (pullback.fst p b) ia ≅ L) (e : L ≅ Q)
    (l : L ⟶ P) (s : L ⟶ K) (c : K ⟶ F) (q : Q ⟶ P) (a : Q ⟶ K)
    (k : Q ⟶ pullback p b)
    (hE1 : E.hom ≫ l = pullback.snd (pullback.fst p b) ia)
    (hE2 : E.hom ≫ s ≫ c = pullback.fst (pullback.fst p b) ia ≫ pullback.snd p b)
    (he1 : e.inv ≫ l = q) (he2 : e.inv ≫ s = a)
    (hk1 : k ≫ pullback.fst p b = q ≫ ia)
    (hk2 : k ≫ pullback.snd p b = a ≫ c) :
    k = e.inv ≫ E.inv ≫ pullback.fst (pullback.fst p b) ia := by
  have h1 : E.inv ≫ pullback.snd (pullback.fst p b) ia = l :=
    E.inv_comp_eq.mpr hE1.symm
  have h2 : E.inv ≫ (pullback.fst (pullback.fst p b) ia ≫ pullback.snd p b) = s ≫ c :=
    E.inv_comp_eq.mpr hE2.symm
  apply pullback.hom_ext
  · rw [hk1]
    symm
    calc
      (e.inv ≫ E.inv ≫ pullback.fst (pullback.fst p b) ia) ≫ pullback.fst p b =
          e.inv ≫ (E.inv ≫ pullback.snd (pullback.fst p b) ia) ≫ ia := by
            simp only [Category.assoc, pullback.condition]
      _ = (e.inv ≫ l) ≫ ia := by rw [h1, Category.assoc]
      _ = q ≫ ia := by rw [he1]
  · rw [hk2]
    symm
    calc
      (e.inv ≫ E.inv ≫ pullback.fst (pullback.fst p b) ia) ≫ pullback.snd p b =
          e.inv ≫ (E.inv ≫ (pullback.fst (pullback.fst p b) ia ≫ pullback.snd p b)) := by
            simp only [Category.assoc]
      _ = (e.inv ≫ s) ≫ c := by rw [h2, Category.assoc]
      _ = a ≫ c := by rw [he2]
end VasiuICM

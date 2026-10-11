import Mathlib.CategoryTheory.NatIso

/-! Pasting component squares with explicit composite presentations. -/

set_option autoImplicit false
universe u₁ u₂ v₁ v₂
open CategoryTheory

namespace VasiuICM.CategoricalRefinement

theorem component_squares_presented
    {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D]
    {P Q S : C ⥤ D} (p : P ≅ Q) (q : Q ≅ S) (M N : C)
    (f₀ : P.obj M ⟶ P.obj N) (f₁ : Q.obj M ⟶ Q.obj N)
    (f₂ : S.obj M ⟶ S.obj N)
    (A : P.obj M ≅ S.obj M) (B : P.obj N ≅ S.obj N)
    (hA : A = p.app M ≪≫ q.app M) (hB : B = p.app N ≪≫ q.app N)
    (hp : p.hom.app M ≫ f₁ = f₀ ≫ p.hom.app N)
    (hq : q.hom.app M ≫ f₂ = f₁ ≫ q.hom.app N) :
    A.hom ≫ f₂ = f₀ ≫ B.hom := by
  subst A B
  simp only [Iso.trans_hom, Iso.app_hom]
  rw [Category.assoc, hq, ← Category.assoc, hp, Category.assoc]

end VasiuICM.CategoricalRefinement

#print axioms VasiuICM.CategoricalRefinement.component_squares_presented

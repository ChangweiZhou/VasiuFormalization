import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace VasiuICM
universe v u
variable {C : Type u} [Category.{v} C] [HasPullbacks C]
  {P S T G V : C} (pa : P ⟶ S) (l : T ⟶ S) (ia : P ⟶ G)
  (p : G ⟶ V) (ca : S ⟶ V)

theorem genericOverlapGround (hpatch : ia ≫ p = pa ≫ ca) :
    pullback.fst pa l ≫ ia ≫ p = pullback.snd pa l ≫ (l ≫ ca) := by
  rw [hpatch, ← Category.assoc, pullback.condition, Category.assoc]

end VasiuICM
#print axioms VasiuICM.genericOverlapGround

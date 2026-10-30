import Mathlib.CategoryTheory.Category.Basic

/-! Opaque categorical composition from two literal readbacks. -/
universe u v
open CategoryTheory
namespace VasiuICM
variable {C : Type u} [Category.{v} C] {X Y Z T U : C}
theorem threefoldComposition_of_readbacks (a : X ⟶ Y) (f : Y ⟶ Z)
    (g : Z ⟶ T) (k : T ⟶ U) (b : X ⟶ T) (z : X ⟶ U)
    (hb : (a ≫ f) ≫ g = b) (hk : b ≫ k = z) :
    a ≫ (f ≫ g ≫ k) = z := by
  rw [← Category.assoc,← Category.assoc,hb,hk]
end VasiuICM
#print axioms VasiuICM.threefoldComposition_of_readbacks

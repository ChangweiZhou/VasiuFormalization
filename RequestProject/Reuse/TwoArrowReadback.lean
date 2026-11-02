import Mathlib.CategoryTheory.Category.Basic

set_option autoImplicit false
universe v u
namespace CategoryTheory
variable {C : Type u} [Category.{v} C]

/-- Opaque composition of exactly two commutative readback squares. -/
theorem twoArrowReadback {S S' V' X X' Y' : C}
    (q : S ⟶ X) (q' : S' ⟶ X') (p' : V' ⟶ Y')
    (e : X ⟶ X') (l' : X' ⟶ Y') (r : S ⟶ S') (v : S' ⟶ V')
    (he : q ≫ e = r ≫ q') (hl : q' ≫ l' = v ≫ p') :
    q ≫ (e ≫ l') = (r ≫ v) ≫ p' :=
  (Category.assoc q e l').symm.trans
    ((congrArg (fun f => f ≫ l') he).trans
      ((Category.assoc r q' l').trans
        ((congrArg (fun f => r ≫ f) hl).trans (Category.assoc r v p').symm)))

end CategoryTheory

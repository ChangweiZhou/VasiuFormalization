import Mathlib.CategoryTheory.Category.Basic
set_option autoImplicit false
open CategoryTheory
namespace CategoryTheory
/-- Projection equations along the same actual route imply equality after
composition. Kept abstract to avoid expanding dependent concrete carriers. -/
theorem groundRouteReadback {C : Type*} [Category C]
    {S X X' T T' B : C}
    (q : S ⟶ X) (g : X ⟶ T) (q' : S ⟶ X') (g' : X' ⟶ T')
    (a : S ⟶ T') (v : T' ⟶ T) (c : T ⟶ B) (c' : T' ⟶ B)
    (h : q ≫ g = a ≫ v) (h' : q' ≫ g' = a) (hc : v ≫ c = c') :
    q ≫ g ≫ c = q' ≫ g' ≫ c' := by
  calc
    q ≫ g ≫ c = (q ≫ g) ≫ c := (Category.assoc _ _ _).symm
    _ = (a ≫ v) ≫ c := congrArg (fun f => f ≫ c) h
    _ = a ≫ (v ≫ c) := Category.assoc _ _ _
    _ = a ≫ c' := congrArg (fun f => a ≫ f) hc
    _ = (q' ≫ g') ≫ c' := congrArg (fun f => f ≫ c') h'.symm
    _ = q' ≫ g' ≫ c' := Category.assoc _ _ _
end CategoryTheory
#print axioms CategoryTheory.groundRouteReadback

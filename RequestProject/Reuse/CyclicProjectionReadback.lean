import Mathlib.CategoryTheory.Category.Basic

/-! Abstract composition certificates for cyclic projection readbacks. -/
set_option autoImplicit false
namespace CategoryTheory
variable {C : Type*} [Category C]

theorem cyclic_ground_readback
    {S S' X X' F F' T T' : C}
    (q : S ⟶ X) (q' : S' ⟶ X') (g : X ⟶ T) (g' : X' ⟶ T')
    (a : S ⟶ F) (b : S' ⟶ F') (r : S ⟶ S')
    (π : F ⟶ T) (π' : F' ⟶ T') (ρ : F ⟶ F') (κ : T ⟶ T')
    (hq : q ≫ g = a ≫ π) (hq' : q' ≫ g' = b ≫ π')
    (hr : r ≫ b = a ≫ ρ) (hπ : π ≫ κ = ρ ≫ π') :
    q ≫ g ≫ κ = (r ≫ q') ≫ g' := by
  calc
    _ = (a ≫ π) ≫ κ := (Category.assoc _ _ _).symm.trans
      (congrArg (fun f => f ≫ κ) hq)
    _ = a ≫ (ρ ≫ π') := (Category.assoc _ _ _).trans
      (congrArg (fun f => a ≫ f) hπ)
    _ = (r ≫ b) ≫ π' := (Category.assoc _ _ _).symm.trans
      (congrArg (fun f => f ≫ π') hr.symm)
    _ = (r ≫ q') ≫ g' := by
      rw [Category.assoc, ← hq', ← Category.assoc]

theorem cyclic_original_readback
    {S S' X X' Y Z V : C}
    (q : S ⟶ X) (q' : S' ⟶ X') (r : S ⟶ S')
    (f : X ⟶ Y) (f' : X' ⟶ Y) (g : Y ⟶ Z)
    (o : S ⟶ V) (o' : S' ⟶ V) (m : V ⟶ Z)
    (hq : q ≫ f ≫ g = o ≫ m) (hq' : q' ≫ f' ≫ g = o' ≫ m)
    (hr : r ≫ o' = o) :
    q ≫ f ≫ g = (r ≫ q') ≫ f' ≫ g := by
  calc
    _ = o ≫ m := hq
    _ = (r ≫ o') ≫ m := congrArg (fun z => z ≫ m) hr.symm
    _ = r ≫ (q' ≫ f' ≫ g) := (Category.assoc _ _ _).trans
      (congrArg (fun z => r ≫ z) hq'.symm)
    _ = _ := (Category.assoc _ _ _).symm

end CategoryTheory
#print axioms CategoryTheory.cyclic_ground_readback
#print axioms CategoryTheory.cyclic_original_readback

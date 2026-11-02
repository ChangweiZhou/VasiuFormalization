import Mathlib.CategoryTheory.Iso

/-! Opaque base-route certificates for a local comparison assembled from
three genuine isomorphisms. No geometric carrier is unfolded here. -/
set_option autoImplicit false
universe u v
namespace CategoryTheory
variable {C : Type u} [Category.{v} C]
variable {N L B Q F K : C}
  (e : N ≅ L) (f : L ≅ B) (d : Q ≅ B)
  (n : N ⟶ F) (q : Q ⟶ F) (l : L ⟶ K) (b : B ⟶ K) (k : K ⟶ F)
  (he : e.hom ≫ l ≫ k = n) (hf : f.inv ≫ l = b) (hd : d.inv ≫ q = b ≫ k)

include he hf hd

theorem localComparison_hom_base :
    (e ≪≫ f ≪≫ d.symm).hom ≫ q = n := by
  have hfb : f.hom ≫ b = l := by
    calc
      _ = f.hom ≫ (f.inv ≫ l) := congrArg (fun r => f.hom ≫ r) hf.symm
      _ = l := by simp only [Iso.hom_inv_id_assoc]
  change (e.hom ≫ f.hom ≫ d.inv) ≫ q = n
  calc
    _ = e.hom ≫ f.hom ≫ (d.inv ≫ q) := by simp only [Category.assoc]
    _ = e.hom ≫ f.hom ≫ (b ≫ k) := by rw [hd]
    _ = e.hom ≫ (f.hom ≫ b) ≫ k := by simp only [Category.assoc]
    _ = e.hom ≫ l ≫ k := by rw [hfb]
    _ = n := he

theorem localComparison_inv_base :
    (e ≪≫ f ≪≫ d.symm).inv ≫ n = q :=
  ((e ≪≫ f ≪≫ d.symm).inv_comp_eq).mpr
    (localComparison_hom_base e f d n q l b k he hf hd).symm

end CategoryTheory

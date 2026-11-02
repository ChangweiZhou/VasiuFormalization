import Mathlib.CategoryTheory.Iso

/- Local inverse words, with the exact given maps. -/
set_option autoImplicit false
open CategoryTheory
namespace VasiuICM
universe v u
variable {𝒞 : Type u} [Category.{v} 𝒞]
  {N Q X Y : 𝒞}
  (n : N ⟶ X) (q : Q ⟶ Y) (e : N ≅ Q)
  (f : X ⟶ Y) (g : Y ⟶ X)
  (hf : n ≫ f = e.hom ≫ q)
  (hg : q ≫ g = e.inv ≫ n)

include hf hg

theorem localRoundTrip_word : n ≫ f ≫ g = n := by
  calc
    n ≫ f ≫ g = (n ≫ f) ≫ g := (Category.assoc _ _ _).symm
    _ = (e.hom ≫ q) ≫ g := congrArg (fun x => x ≫ g) hf
    _ = e.hom ≫ (q ≫ g) := Category.assoc _ _ _
    _ = e.hom ≫ (e.inv ≫ n) := congrArg (fun x => e.hom ≫ x) hg
    _ = n := by simp only [Iso.hom_inv_id_assoc]

theorem localRoundTrip_reverse_word : q ≫ g ≫ f = q :=
  localRoundTrip_word q n e.symm g f hg hf

end VasiuICM
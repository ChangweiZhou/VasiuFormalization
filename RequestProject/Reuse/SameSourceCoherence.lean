import RequestProject.Reuse.GroupIsoReadbackReflection
set_option autoImplicit false
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.SameSourceCoherence
variable {I : Type v} {W : Scheme.{u}} (X : I → Scheme.{u}) (q : ∀ i, W ⟶ X i)
  [∀ i, Epi (q i)]

 theorem hom_unique (i j : I) (f g : X i ⟶ X j)
    (hf : q i ≫ f = q j) (hg : q i ≫ g = q j) : f = g :=
  (cancel_epi (q i)).mp (hf.trans hg.symm)

variable (e : ∀ i j, X i ≅ X j) (he : ∀ i j, q i ≫ (e i j).hom = q j)

include he in
 theorem diagonal (i : I) : e i i = Iso.refl (X i) := by
  apply Iso.ext
  exact hom_unique X q i i (e i i).hom (𝟙 _) (he i i) (Category.comp_id _)

include he in
 theorem cocycle (i j k : I) : e i j ≪≫ e j k = e i k := by
  apply Iso.ext
  apply hom_unique X q i k
  · change q i ≫ (e i j).hom ≫ (e j k).hom = q k
    rw [← Category.assoc, he i j, he j k]
  · exact he i k

include he in
 theorem inverse (i j : I) : e j i = (e i j).symm := by
  apply Iso.ext
  apply hom_unique X q j i
  · exact he j i
  · change q j ≫ (e i j).inv = q i
    rw [← he i j, Category.assoc, Iso.hom_inv_id, Category.comp_id]

include he in
 theorem iso_unique (i j : I) (f : X i ≅ X j)
    (hf : q i ≫ f.hom = q j) : f = e i j := by
  apply Iso.ext
  exact hom_unique X q i j f.hom (e i j).hom hf (he i j)

end VasiuICM.SameSourceCoherence
#print axioms VasiuICM.SameSourceCoherence.cocycle
#print axioms VasiuICM.SameSourceCoherence.diagonal
#print axioms VasiuICM.SameSourceCoherence.inverse

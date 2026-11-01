import Mathlib.CategoryTheory.EpiMono
import Mathlib.CategoryTheory.Iso

/-! Inverse laws reflected from full readbacks along epimorphisms.
For the actual overlap these are the produced fpqc projections. -/
set_option autoImplicit false
namespace VasiuICM
open CategoryTheory
variable {C : Type*} [Category C]
variable {XF YF XS YS : C}
variable (qX : XF ⟶ XS) (qY : YF ⟶ YS) [Epi qX] [Epi qY]
variable (e : XF ≅ YF) (f : XS ⟶ YS) (g : YS ⟶ XS)
variable (hf : qX ≫ f = e.hom ≫ qY) (hg : qY ≫ g = e.inv ≫ qX)

include hf hg in
theorem twoPatch_forward_inverse : f ≫ g = 𝟙 XS := by
  apply (cancel_epi qX).mp
  rw [← Category.assoc, hf, Category.assoc, hg, Iso.hom_inv_id_assoc, Category.comp_id]

include hf hg in
theorem twoPatch_inverse_forward : g ≫ f = 𝟙 YS := by
  apply (cancel_epi qY).mp
  rw [← Category.assoc, hg, Category.assoc, hf, Iso.inv_hom_id_assoc, Category.comp_id]

/-- This contains actual proved inverse laws; no inverse-law premise is accepted. -/
def twoPatchIsoFromFullReadbacks : XS ≅ YS where
  hom := f
  inv := g
  hom_inv_id := twoPatch_forward_inverse qX qY e f g hf hg
  inv_hom_id := twoPatch_inverse_forward qX qY e f g hf hg

end VasiuICM
#print axioms VasiuICM.twoPatch_forward_inverse
#print axioms VasiuICM.twoPatch_inverse_forward

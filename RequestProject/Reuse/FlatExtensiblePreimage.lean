import RequestProject.Reuse.FlatPrimeHeight
import RequestProject.Vasiu.GenericFibreRange
import Mathlib.AlgebraicGeometry.Morphisms.Flat

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
open ICMGeometry
variable {O A B : Type} [CommRing O] [CommRing A] [CommRing B]

theorem flatSpecPreimage_codim_two (g : A →+* B)
    (hg : Flat (Spec.map (CommRingCat.ofHom g))) (U : (Spec (.of A)).Opens)
    (hU : ∀ y : Spec (.of A), y ∉ U →
      (2 : WithBot ℕ∞) ≤ ringKrullDim ((Spec (.of A)).presheaf.stalk y)) :
    ∀ x : Spec (.of B), x ∉ (Spec.map (CommRingCat.ofHom g)) ⁻¹ᵁ U →
      (2 : WithBot ℕ∞) ≤ ringKrullDim ((Spec (.of B)).presheaf.stalk x) := by
  intro x hx
  exact (hU _ hx).trans (FlatPrimeHeight.affineStalk_ringKrullDim_le g
    ((HasRingHomProperty.Spec_iff (P := @Flat)).mp hg) x)

theorem genericFibre_subset_preimage {X Y : Scheme} (q : X ⟶ Y)
    (f : Y ⟶ baseScheme O) (U : Y.Opens)
    (hU : Set.range (genericFibreProj f).base ⊆ U) :
    Set.range (genericFibreProj (q ≫ f)).base ⊆ q ⁻¹ᵁ U := by
  rw [← genericFibreProj_range_preimage]
  exact fun _ hx => hU hx
end VasiuICM
#print axioms VasiuICM.flatSpecPreimage_codim_two
#print axioms VasiuICM.genericFibre_subset_preimage

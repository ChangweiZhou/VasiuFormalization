import RequestProject.Reuse.IntegralPrimeHeight
import RequestProject.Reuse.ClosedMapSaturatedOpen
import RequestProject.Vasiu.GenericFibreRange
import Mathlib.AlgebraicGeometry.Morphisms.Integral

/- Literal open and the unchanged generic-fibre/codimension obligations of
Va3's extensible pair. No replacement test predicate, no QC or Noetherian
hypothesis. Flatness of the structural map is carried separately. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM
open ICMGeometry
variable {O A B : Type} [CommRing O] [CommRing A] [CommRing B]

def integralSaturatedOpen (g : A →+* B) (hg : g.IsIntegral)
    (U : (Spec (.of B)).Opens) : (Spec (.of A)).Opens := by
  let q := Spec.map (CommRingCat.ofHom g)
  letI : IsIntegralHom q := IsIntegralHom.SpecMap_iff.mpr hg
  exact ⟨closedMapSaturatedOpen q.base U,
    closedMapSaturatedOpen_isOpen q.base q.isClosedMap U U.2⟩

theorem integralSaturatedOpen_preimage_subset (g : A →+* B) (hg : g.IsIntegral)
    (U : (Spec (.of B)).Opens) :
    (Spec.map (CommRingCat.ofHom g)) ⁻¹ᵁ integralSaturatedOpen g hg U ≤ U :=
  closedMapSaturatedOpen_preimage_subset _ _

theorem integralSaturatedOpen_codim_two (g : A →+* B) (hg : g.IsIntegral)
    (U : (Spec (.of B)).Opens)
    (hU : ∀ x : Spec (.of B), x ∉ U →
      (2 : WithBot ℕ∞) ≤ ringKrullDim ((Spec (.of B)).presheaf.stalk x)) :
    ∀ y : Spec (.of A), y ∉ integralSaturatedOpen g hg U →
      (2 : WithBot ℕ∞) ≤ ringKrullDim ((Spec (.of A)).presheaf.stalk y) := by
  intro y hy
  have hy' : y ∈ (Spec.map (CommRingCat.ofHom g)).base '' (U : Set (Spec (.of B)))ᶜ :=
    Classical.not_not.mp hy
  obtain ⟨x,hx,rfl⟩ := hy'
  exact (hU x hx).trans (SaturatedOpenIntegralHeight.affineStalk_ringKrullDim_le g hg x)

theorem integralSaturatedOpen_genericFibre (g : A →+* B) (hg : g.IsIntegral)
    (f : Spec (.of A) ⟶ baseScheme O) (U : (Spec (.of B)).Opens)
    (hU : Set.range (genericFibreProj (Spec.map (CommRingCat.ofHom g) ≫ f)).base ⊆ U) :
    Set.range (genericFibreProj f).base ⊆ integralSaturatedOpen g hg U := by
  intro y hy
  apply (mem_closedMapSaturatedOpen_iff _ _ y).mpr
  intro x hxy
  apply hU
  rw [← genericFibreProj_range_preimage]
  change (Spec.map (CommRingCat.ofHom g)).base x ∈ Set.range (genericFibreProj f).base
  rwa [hxy]
end VasiuICM
#print axioms VasiuICM.integralSaturatedOpen_codim_two
#print axioms VasiuICM.integralSaturatedOpen_genericFibre

import RequestProject.Vasiu.IdentityPrincipalPartsOffImage
import RequestProject.Vasiu.ModuleSectionsAcrossZeroOpen

/-! # Principal-parts sections on a whole base preimage

Restriction to an identity neighborhood is bijective when that neighborhood
contains exactly the identity over the chosen base open. The proof glues
with zero on the complement of the original identity image.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace VasiuICM.AbelianSchemeCore

variable {S : Scheme.{u}} (A : AbelianSchemeCore S)

theorem identityPrincipalParts_restriction_bijective
    (V : S.Opens) (U : A.carrier.Opens)
    (hUV : U ≤ A.hom ⁻¹ᵁ V) (hpre : A.one ⁻¹ᵁ U = V) (n : ℕ) :
    Function.Bijective
      ((A.identityPrincipalPartsModule n).presheaf.map (homOfLE hUV).op) := by
  letI : IsClosedImmersion (A.one ≫ A.hom) := by
    rw [A.toCommGroupSchemeOver.one_hom]
    infer_instance
  letI : IsClosedImmersion A.one := IsClosedImmersion.of_comp A.one A.hom
  let C : A.carrier.Opens :=
    ⟨(Set.range A.one.base)ᶜ, A.one.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  let W : A.carrier.Opens := (A.hom ⁻¹ᵁ V) ⊓ C
  have hcover : A.hom ⁻¹ᵁ V ≤ U ⊔ W := by
    intro x hx
    by_cases he : x ∈ Set.range A.one.base
    · obtain ⟨s, rfl⟩ := he
      left
      have hs : s ∈ A.one ⁻¹ᵁ (A.hom ⁻¹ᵁ V) := hx
      rw [← Scheme.Hom.comp_preimage, A.toCommGroupSchemeOver.one_hom,
        Scheme.Hom.id_preimage] at hs
      have hu : s ∈ A.one ⁻¹ᵁ U := by rwa [hpre]
      exact hu
    · right
      exact ⟨hx, he⟩
  apply Scheme.Modules.restriction_bijective_across_zero_open
    (A.identityPrincipalPartsModule n) U W (A.hom ⁻¹ᵁ V) hUV inf_le_left hcover
  intro T hTW z
  exact A.identityPrincipalParts_section_eq_zero_of_disjoint_image T
    (fun x hx => (hTW hx).2) n z

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.identityPrincipalParts_restriction_bijective

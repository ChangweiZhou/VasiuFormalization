import RequestProject.Vasiu.ClosedImmersionIdealOffImage
import RequestProject.Vasiu.IdealPrincipalPartsVanishing
import RequestProject.Vasiu.IdentityDivisorExactSequence

/-! # The actual principal-parts sheaf vanishes off the original identity

At every point outside the original identity image, a produced affine
neighborhood has zero principal-parts sections on every subopen, for every
power. This proves actual local sheaf vanishing, rather than a statement
only about one space of affine global sections.
-/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace VasiuICM.AbelianSchemeCore

variable {S : Scheme.{u}} (A : AbelianSchemeCore S)

theorem exists_identity_principal_parts_zero_neighborhood
    (x : A.carrier) (hx : x ∉ Set.range A.one.base) :
    ∃ U : A.carrier.affineOpens, x ∈ U.1 ∧
      ∀ (W : A.carrier.Opens), W ≤ U.1 → ∀ n : ℕ,
        ∀ z : Γ(A.identityPrincipalPartsModule n, W), z = 0 := by
  letI : IsClosedImmersion (A.one ≫ A.hom) := by
    rw [A.toCommGroupSchemeOver.one_hom]
    infer_instance
  letI : IsClosedImmersion A.one := IsClosedImmersion.of_comp A.one A.hom
  obtain ⟨U, hxU, hdisj, hI⟩ := exists_affine_ker_eq_top_off_image A.one x hx
  refine ⟨U, hxU, ?_⟩
  intro W hWU n z
  apply TopCat.Presheaf.IsSheaf.section_ext (A.identityPrincipalPartsModule n).isSheaf
  intro y hy
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, hVW⟩ :=
    A.carrier.isBasis_affineOpens.exists_subset_of_mem_open hy W.isOpen
  let V' : A.carrier.affineOpens := ⟨V, hV⟩
  have hIV : A.one.ker.ideal V' = ⊤ := by
    rw [← A.one.ker.map_ideal (U := V') (V := U) (hVW.trans hWU), hI, Ideal.map_top]
  have hpow : (A.one.ker ^ n).ideal V' = ⊤ := by
    change (A.one.ker.ideal V') ^ n = ⊤
    simp only [hIV, Ideal.top_pow]
  refine ⟨V, hVW, hyV, ?_⟩
  have hz := (A.one.ker ^ n).principalParts_section_eq_zero_of_ideal_eq_top V' hpow
    ((A.identityPrincipalPartsModule n).presheaf.map (homOfLE hVW).op z)
  simpa only [map_zero] using! hz

/-- On any original open disjoint from the identity image, all actual
principal-parts sections vanish. -/
theorem identityPrincipalParts_section_eq_zero_of_disjoint_image
    (W : A.carrier.Opens) (hW : ∀ x ∈ W, x ∉ Set.range A.one.base)
    (n : ℕ) (z : Γ(A.identityPrincipalPartsModule n, W)) : z = 0 := by
  apply TopCat.Presheaf.IsSheaf.section_ext (A.identityPrincipalPartsModule n).isSheaf
  intro x hx
  obtain ⟨U, hxU, hzero⟩ := A.exists_identity_principal_parts_zero_neighborhood x (hW x hx)
  refine ⟨W ⊓ U.1, inf_le_left, ⟨hx, hxU⟩, ?_⟩
  have hz := hzero (W ⊓ U.1) inf_le_right n
    ((A.identityPrincipalPartsModule n).presheaf.map (homOfLE inf_le_left).op z)
  simpa only [map_zero] using! hz

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.exists_identity_principal_parts_zero_neighborhood
#print axioms VasiuICM.AbelianSchemeCore.identityPrincipalParts_section_eq_zero_of_disjoint_image

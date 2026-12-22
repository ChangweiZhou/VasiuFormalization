import RequestProject.Vasiu.IdentityPrincipalPartsCechLifting
import RequestProject.Vasiu.IdentityPrincipalPartsOffImage
import RequestProject.Vasiu.OriginalAffineFrameSectionExact

/-! # The actual identity-chart obstruction to global lifting

On the whole preimage of a base open, every principal part has an original
lift on the chosen affine identity chart and the zero lift off the identity.
The exact remaining global lifting condition is their original overlap
function being a coboundary. The condition is proved, not assumed to vanish.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace VasiuICM.AbelianSchemeCore

variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

theorem identityPrincipalParts_global_lifting_criterion
    (V : S.Opens) (U : A.carrier.affineOpens)
    (hUV : U.1 ≤ A.hom ⁻¹ᵁ V) (hpre : A.one ⁻¹ᵁ U.1 = V)
    (n : ℕ) (η : Γ(A.identityDivisorModule n, U.1))
    (hη : Scheme.Modules.IsFrameOn η U.1) :
    ∃ (W : A.carrier.Opens) (hWT : W ≤ A.hom ⁻¹ᵁ V),
      (∀ p ∈ W, p ∉ Set.range A.one.base) ∧
      A.hom ⁻¹ᵁ V ≤ U.1 ⊔ W ∧
      ∀ z : Γ(A.identityPrincipalPartsModule n, A.hom ⁻¹ᵁ V),
        ∃ x : Γ(A.identityDivisorModule n, U.1),
          Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) U.1 x =
            (A.identityPrincipalPartsModule n).presheaf.map (homOfLE hUV).op z ∧
          ((∃ w : Γ(A.identityDivisorModule n, A.hom ⁻¹ᵁ V),
            Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) (A.hom ⁻¹ᵁ V) w = z) ↔
          ∃ (a : Γ(A.carrier, U.1)) (b : Γ(A.carrier, W)),
            (A.identityDivisorModule n).presheaf.map (homOfLE inf_le_left).op x =
              Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) (U.1 ⊓ W)
                (A.carrier.presheaf.map (homOfLE inf_le_left).op a -
                  A.carrier.presheaf.map (homOfLE inf_le_right).op b)) := by
  letI : IsClosedImmersion (A.one ≫ A.hom) := by
    rw [A.toCommGroupSchemeOver.one_hom]
    infer_instance
  letI : IsClosedImmersion A.one := IsClosedImmersion.of_comp A.one A.hom
  let C : A.carrier.Opens :=
    ⟨(Set.range A.one.base)ᶜ, A.one.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  let W : A.carrier.Opens := (A.hom ⁻¹ᵁ V) ⊓ C
  have hcover : A.hom ⁻¹ᵁ V ≤ U.1 ⊔ W := by
    intro p hp
    by_cases he : p ∈ Set.range A.one.base
    · obtain ⟨s, rfl⟩ := he
      left
      have hs : s ∈ A.one ⁻¹ᵁ (A.hom ⁻¹ᵁ V) := hp
      rw [← Scheme.Hom.comp_preimage, A.toCommGroupSchemeOver.one_hom,
        Scheme.Hom.id_preimage] at hs
      have hu : s ∈ A.one ⁻¹ᵁ U.1 := by rwa [hpre]
      exact hu
    · exact Or.inr ⟨hp, he⟩
  refine ⟨W, inf_le_left, (fun p hp => hp.2), hcover, ?_⟩
  intro z
  obtain ⟨x, hx⟩ := originalAffineFrame_cokernel_app_surjective
    (A.unitToIdentityDivisor n) U η hη
    ((A.identityPrincipalPartsModule n).presheaf.map (homOfLE hUV).op z)
  refine ⟨x, hx, ?_⟩
  have hy : Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) W
      (0 : Γ(A.identityDivisorModule n, W)) =
      (A.identityPrincipalPartsModule n).presheaf.map (homOfLE (show W ≤ A.hom ⁻¹ᵁ V from inf_le_left)).op z := by
    rw [map_zero]
    exact (A.identityPrincipalParts_section_eq_zero_of_disjoint_image W
      (fun p hp => hp.2) n _).symm
  simpa only [map_zero, sub_zero] using!
    A.identityPrincipalParts_lift_iff_cech_coboundary n (A.hom ⁻¹ᵁ V) U.1 W
      hUV inf_le_left hcover z x 0 hx hy

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.identityPrincipalParts_global_lifting_criterion

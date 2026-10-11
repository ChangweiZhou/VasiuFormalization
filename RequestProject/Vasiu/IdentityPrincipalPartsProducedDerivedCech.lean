import RequestProject.Vasiu.IdentityPrincipalPartsOpenDerivedObstruction
import RequestProject.Vasiu.IdentityPrincipalPartsProducedLiftingCriterion

/-! # Produced original Cech data computes the vanishing of the derived obstruction

Near each original base point, the identity chart and actual local lifts
are constructed. The resulting literal coboundary condition is equivalent
to vanishing of the actual Ext connecting class on that whole preimage.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry

namespace VasiuICM.AbelianSchemeCore

variable {R : Type u} [CommRing R]
  (A : AbelianSchemeCore (Spec (CommRingCat.of R)))
  [SmoothOfRelativeDimension 1 A.hom]

theorem exists_identityPrincipalParts_derived_cech_criterion
    (s : Spec (CommRingCat.of R)) (n : ℕ) :
    ∃ (V : (Spec (CommRingCat.of R)).affineOpens) (U : A.carrier.affineOpens)
      (hUV : U.1 ≤ A.hom ⁻¹ᵁ V.1),
      s ∈ V.1 ∧ A.one ⁻¹ᵁ U.1 = V.1 ∧
      ∃ (W : A.carrier.Opens) (hWT : W ≤ A.hom ⁻¹ᵁ V.1),
        (∀ p ∈ W, p ∉ Set.range A.one.base) ∧
        A.hom ⁻¹ᵁ V.1 ≤ U.1 ⊔ W ∧
        ∀ z : Γ(A.identityPrincipalPartsModule n, A.hom ⁻¹ᵁ V.1),
          ∃ x : Γ(A.identityDivisorModule n, U.1),
            Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) U.1 x =
              (A.identityPrincipalPartsModule n).presheaf.map (homOfLE hUV).op z ∧
            (A.identityPrincipalPartsOpenDerivedObstruction n (A.hom ⁻¹ᵁ V.1) z = 0 ↔
            ∃ (a : Γ(A.carrier, U.1)) (b : Γ(A.carrier, W)),
              (A.identityDivisorModule n).presheaf.map (homOfLE inf_le_left).op x =
                Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) (U.1 ⊓ W)
                  (A.carrier.presheaf.map (homOfLE inf_le_left).op a -
                    A.carrier.presheaf.map (homOfLE inf_le_right).op b)) := by
  obtain ⟨V, U, hUV, hs, hpre, W, hWT, hW, hcover, H⟩ :=
    A.exists_identityPrincipalParts_lifting_criterion s n
  refine ⟨V, U, hUV, hs, hpre, W, hWT, hW, hcover, ?_⟩
  intro z
  obtain ⟨x, hx, hcriterion⟩ := H z
  exact ⟨x, hx, (A.identityPrincipalPartsOpenDerivedObstruction_eq_zero_iff
    n (A.hom ⁻¹ᵁ V.1) z).trans hcriterion⟩

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.exists_identityPrincipalParts_derived_cech_criterion

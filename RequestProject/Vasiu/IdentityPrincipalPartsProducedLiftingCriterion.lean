import RequestProject.Vasiu.IdentityPrincipalPartsGlobalLiftingCriterion
import RequestProject.Vasiu.IdentityPrincipalPartsSheafCoefficients

/-! # Produced original Cech lifting data near every base point

The identity chart and both original local lifts needed for the lifting
criterion are constructed from the smooth relative curve. The unresolved
condition is exactly the stated coboundary equation on that actual cover.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry

namespace VasiuICM.AbelianSchemeCore

variable {R : Type u} [CommRing R]
  (A : AbelianSchemeCore (Spec (CommRingCat.of R)))
  [SmoothOfRelativeDimension 1 A.hom]

theorem exists_identityPrincipalParts_lifting_criterion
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
            ((∃ w : Γ(A.identityDivisorModule n, A.hom ⁻¹ᵁ V.1),
              Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) (A.hom ⁻¹ᵁ V.1) w = z) ↔
            ∃ (a : Γ(A.carrier, U.1)) (b : Γ(A.carrier, W)),
              (A.identityDivisorModule n).presheaf.map (homOfLE inf_le_left).op x =
                Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) (U.1 ⊓ W)
                  (A.carrier.presheaf.map (homOfLE inf_le_left).op a -
                    A.carrier.presheaf.map (homOfLE inf_le_right).op b)) := by
  obtain ⟨V, U, hUV, hpre, hs, t, ht, hI, H⟩ :=
    A.exists_identity_principal_parts_sheaf_coefficients s
  letI := IdentityChart.coefficientAlgebra A.hom U V hUV
  letI : Module Γ(Spec (CommRingCat.of R), V.1)
      Γ(A.identityPrincipalPartsModule n, U.1) :=
    Module.compHom _ (algebraMap Γ(Spec (CommRingCat.of R), V.1) Γ(A.carrier, U.1))
  letI : IsScalarTower Γ(Spec (CommRingCat.of R), V.1) Γ(A.carrier, U.1)
      Γ(A.identityPrincipalPartsModule n, U.1) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  obtain ⟨η, hη, E, hE⟩ := H n
  exact ⟨V, U, hUV, hs, hpre,
    A.identityPrincipalParts_global_lifting_criterion V.1 U hUV hpre n η hη⟩

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.exists_identityPrincipalParts_lifting_criterion

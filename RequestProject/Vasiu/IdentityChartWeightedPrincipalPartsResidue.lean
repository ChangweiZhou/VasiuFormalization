import RequestProject.Vasiu.IdentityChartPrincipalPartsQuotient
import RequestProject.Vasiu.PrincipalAugmentationWeightedResidue

/-! # Weighted residue on actual principal-parts sheaf sections

The original quotient comparison transports the explicit weighted Taylor
coefficient to actual pushforward sections. The theorem keeps both the
original sheaf projection and its literal Taylor coefficient formula.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry nonZeroDivisors

namespace VasiuICM.AbelianSchemeCore

variable {S : Scheme.{u}} (A : AbelianSchemeCore S)

/-- Transport the actual coefficient residue through the original sheaf quotient. -/
theorem identity_principal_parts_weighted_residue_on_chart
    (U : A.carrier.affineOpens) (V : S.affineOpens)
    (hUV : U.1 ≤ A.hom ⁻¹ᵁ V.1) (hpre : A.one ⁻¹ᵁ U.1 = V.1)
    (t : Γ(A.carrier, U.1)) (ht : t ∈ nonZeroDivisors Γ(A.carrier, U.1))
    (hIdeal : A.one.ker.ideal U = Ideal.span {t}) :
    letI := IdentityChart.coefficientAlgebra A.hom U V hUV
    let σ := IdentityChart.augmentation A.hom A.one
      A.toCommGroupSchemeOver.one_hom U V hUV hpre
    ∀ (hI : RingHom.ker σ.toRingHom = Ideal.span {t})
      (g : PowerSeries Γ(S, V.1)), IsUnit g → ∀ n : ℕ,
      ∃ η : Γ(A.identityDivisorModule (n + 1), U.1),
        Scheme.Modules.IsFrameOn η U.1 ∧
        ∃ E : Γ((Scheme.Modules.pushforward A.hom).obj
            (A.identityPrincipalPartsModule (n + 1)), V.1) ≃ₗ[Γ(S, V.1)]
            Γ(A.carrier, U.1) ⧸ (RingHom.ker σ.toRingHom) ^ (n + 1),
          ∃ r : Γ((Scheme.Modules.pushforward A.hom).obj
              (A.identityPrincipalPartsModule (n + 1)), V.1) →ₗ[Γ(S, V.1)] Γ(S, V.1),
            r = (principalAugmentationWeightedJetResidue σ ht hI n g).comp E.toLinearMap ∧
            Function.Surjective r ∧
            ∀ c : Γ(A.carrier, U.1),
              (A.identityPrincipalPartsModule (n + 1)).presheaf.map (homOfLE hUV).op
                (E.symm (Ideal.Quotient.mk ((RingHom.ker σ.toRingHom) ^ (n + 1)) c)) =
                  Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection (n + 1)) U.1
                    (HSMul.hSMul (α := Γ(A.carrier, U.1))
                      (β := Γ(A.identityDivisorModule (n + 1), U.1)) c η) ∧
              r (E.symm (Ideal.Quotient.mk ((RingHom.ker σ.toRingHom) ^ (n + 1)) c)) =
                principalAugmentationWeightedJetResidue σ ht hI n g
                  (Ideal.Quotient.mk ((RingHom.ker σ.toRingHom) ^ (n + 1)) c) := by
  letI := IdentityChart.coefficientAlgebra A.hom U V hUV
  dsimp only
  intro hI g hg n
  let σ := IdentityChart.augmentation A.hom A.one
    A.toCommGroupSchemeOver.one_hom U V hUV hpre
  obtain ⟨η, hη, E, hE⟩ := A.identity_principal_parts_pushforward_quotient_on_chart
    U V hUV hpre t ht hIdeal (n + 1)
  let r := (principalAugmentationWeightedJetResidue σ ht hI n g).comp E.toLinearMap
  refine ⟨η, hη, E, r, rfl,
    (principalAugmentationWeightedJetResidue_surjective σ ht hI n g hg).comp E.surjective, ?_⟩
  intro c
  refine ⟨hE c, ?_⟩
  change principalAugmentationWeightedJetResidue σ ht hI n g
    (E (E.symm (Ideal.Quotient.mk ((RingHom.ker σ.toRingHom) ^ (n + 1)) c))) = _
  rw [E.apply_symm_apply]

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.identity_principal_parts_weighted_residue_on_chart

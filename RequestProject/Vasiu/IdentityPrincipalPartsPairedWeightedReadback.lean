import RequestProject.Vasiu.IdentityPrincipalPartsPairedPushforward

/-! Literal named weighted residue of original pushforward principal parts,
read from an actual local lift by the retained ideal-power frame.
The coefficient ring is STILL Γ(S,V); no field-base identification is made. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore

theorem identityPrincipalParts_paired_weighted_readback
    {S : Scheme.{u}} (A : AbelianSchemeCore S)
    (U : A.carrier.affineOpens) (V : S.affineOpens)
    (hUV : U.1 ≤ A.hom ⁻¹ᵁ V.1) (hpre : A.one ⁻¹ᵁ U.1 = V.1)
    (τ : Γ(A.carrier,U.1)) (hτ : τ ∈ nonZeroDivisors Γ(A.carrier,U.1))
    (hIdeal : A.one.ker.ideal U = Ideal.span {τ}) (n : ℕ) :
    letI := IdentityChart.coefficientAlgebra A.hom U V hUV
    let σ := IdentityChart.augmentation A.hom A.one
      A.toCommGroupSchemeOver.one_hom U V hUV hpre
    ∃ hker : RingHom.ker σ.toRingHom = Ideal.span {τ},
      ∃ ξ : Γ((A.one.ker ^ (n+1)).toModules,U.1),
        Scheme.Modules.IsFrameOn ξ U.1 ∧
        Scheme.Modules.Hom.app (A.one.ker ^ (n+1)).toModulesι U.1 ξ = τ ^ (n+1) ∧
        ∃ E : Γ((Scheme.Modules.pushforward A.hom).obj
            (A.identityPrincipalPartsModule (n+1)),V.1) ≃ₗ[Γ(S,V.1)]
            (Γ(A.carrier,U.1) ⧸ (RingHom.ker σ.toRingHom) ^ (n+1)),
          ∀ g : PowerSeries Γ(S,V.1),
            ∀ z : Γ((Scheme.Modules.pushforward A.hom).obj
                (A.identityPrincipalPartsModule (n+1)),V.1),
              ∀ a : Γ(A.identityDivisorModule (n+1),U.1),
                Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection (n+1)) U.1 a =
                  (A.identityPrincipalPartsModule (n+1)).presheaf.map (homOfLE hUV).op z →
                principalAugmentationWeightedJetResidue σ hτ hker n g (E z) =
                  PowerSeries.coeff n (principalAugmentationTaylor σ hτ hker
                    (Scheme.Modules.localHomEval a ξ) * g) := by
  letI := IdentityChart.coefficientAlgebra A.hom U V hUV
  letI : IsClosedImmersion (A.one ≫ A.hom) := by
    rw [A.toCommGroupSchemeOver.one_hom]
    infer_instance
  letI : IsClosedImmersion A.one := IsClosedImmersion.of_comp A.one A.hom
  let σ := IdentityChart.augmentation A.hom A.one
    A.toCommGroupSchemeOver.one_hom U V hUV hpre
  have hker : RingHom.ker σ.toRingHom = Ideal.span {τ} :=
    (IdentityChart.augmentation_ker A.hom A.one
      A.toCommGroupSchemeOver.one_hom U V hUV hpre).trans hIdeal
  obtain ⟨ξ,hξ,hinc,η,hη,hpair,hcan,E,hE⟩ :=
    A.identityPrincipalParts_paired_pushforward_readback U V hUV hpre τ hτ hIdeal (n+1)
  refine ⟨hker,ξ,hξ,hinc,E,?_⟩
  intro g z a ha
  rw [hE z a ha, principalAugmentationWeightedJetResidue_mk]

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityPrincipalParts_paired_weighted_readback

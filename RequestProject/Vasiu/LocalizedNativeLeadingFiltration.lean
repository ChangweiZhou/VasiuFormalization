import RequestProject.Vasiu.LocalizedGeneratorCartierAllFrames
import RequestProject.Vasiu.OriginalNativeLeadingSurjective
import RequestProject.Vasiu.IdentityDistinguishedFramedSupportCover

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules ActualCech

/-- Names the actual all-order native coefficient conclusions, with the
same chart and same ideal frames retained. No conclusion is assumed. -/
def HasNativeLeadingFiltration {S : Scheme.{u}} [IsAffine S]
    (A : AbelianSchemeCore S) (O : A.carrier.affineOpens)
    (hpre : A.one ⁻¹ᵁ O.1 = ⊤)
    (ξ : ∀ n : ℕ, Γ((A.one.ker ^ n).toModules,O.1)) : Prop :=
  ∀ n : ℕ, 0 < n →
    Function.Surjective (A.identityDivisorLeadingCoefficient (n+1) O
      ⟨⊤,isAffineOpen_top S⟩ le_top hpre (ξ (n+1))) ∧
    ∃ E : (Γ((pushforward A.hom).obj (A.identityDivisorModule (n+1)),⊤) ⧸
        LinearMap.range (A.identityDivisorBaseOrderMap (Nat.le_succ n))) ≃ₗ[Γ(S,⊤)] Γ(S,⊤),
      ∀ s : Γ((pushforward A.hom).obj (A.identityDivisorModule (n+1)),⊤),
        E (Submodule.Quotient.mk s) =
          A.identityDivisorLeadingCoefficient (n+1) O
            ⟨⊤,isAffineOpen_top S⟩ le_top hpre (ξ (n+1)) s

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  (A : AbelianSchemeCore (Spec (.of R))) [SmoothOfRelativeDimension 1 A.hom]

/-- ONE produced base neighborhood and ONE identity chart carry the actual
surjective leading coefficients and adjacent quotient identifications in all
orders at least two. No quotient basis, witness, or coefficient generator is
an input. The shared regular equation and ideal frames are retained. -/
theorem exists_localized_nativeLeadingFiltration (s : Spec (.of R)) :
    ∃ V : (Spec (.of R)).affineOpens, s ∈ V.1 ∧
      letI : IsAffine V.1.toScheme := V.2
      let B := A.baseChange V.1.ι
      ∃ (O : B.carrier.affineOpens) (hpre : B.one ⁻¹ᵁ O.1 = ⊤)
        (t : Γ(B.carrier,O.1)), t ∈ nonZeroDivisors Γ(B.carrier,O.1) ∧
        B.one.ker.ideal O = Ideal.span {t} ∧
        ∃ ξ : ∀ n : ℕ, Γ((B.one.ker ^ n).toModules,O.1),
          (∀ n, IsFrameOn (ξ n) O.1) ∧
          (∀ n, Hom.app (B.one.ker ^ n).toModulesι O.1 (ξ n) = t^n) ∧
          HasNativeLeadingFiltration B O hpre ξ := by
  classical
  obtain ⟨V,hs,O,η,z,hO,hη,hz,hall,t,ht,hI,hpower⟩ :=
    A.exists_localized_generator_cartier_and_all_frames s
  let B := A.baseChange V.1.ι
  letI : IsAffine V.1.toScheme := V.2
  letI : IsLocallyNoetherian V.1.toScheme :=
    isLocallyNoetherian_of_isOpenImmersion V.1.ι
  letI : IsNoetherianRing Γ(V.1,⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤,isAffineOpen_top V.1.toScheme⟩
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  letI : SmoothOfRelativeDimension 1 B.hom := by
    change SmoothOfRelativeDimension 1 (CategoryTheory.Limits.pullback.snd A.hom V.1.ι)
    exact MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1)
      A.hom V.1.ι inferInstance
  choose ξ hξ hξimage using hpower
  -- One fixed finite affine cover and one actual witness work for all orders.
  obtain ⟨κ,U,θ,hU,hcover,hθ,hoff,hinter,hzero⟩ :=
    B.exists_identity_distinguished_finite_affine_framed_support_cover 1 O hO η hη
  obtain ⟨w⟩ := B.exists_principalPartsCechWitness 1 ⊤ (fun i => (U i).1)
    (fun _ => le_top) (fun i => (U i).2) z
  refine ⟨V,hs,O,hO,t,ht,hI,ξ,hξ,hξimage,?_⟩
  intro n hn
  obtain ⟨b⟩ := (hall (n+1)).2
  have hξone : Hom.app (B.one.ker ^ (1 : ℕ)).toModulesι O.1 (ξ 1) = t := by
    simpa only [pow_one] using! hξimage 1
  constructor
  · exact B.identityDivisor_nativeLeadingCoefficient_surjective
      O hO η hη z hz U hcover w n hn b t hI
      (ξ 1) (ξ (n+1)) (hξ (n+1)) hξone (hξimage (n+1))
  · exact B.exists_identityDivisor_adjacent_quotient_leading_equiv
      O hO η hη z hz U hcover w n hn b t hI
      (ξ 1) (ξ n) (hξ n) (ξ (n+1)) (hξ (n+1))
      hξone (hξimage n) (hξimage (n+1))

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_localized_nativeLeadingFiltration

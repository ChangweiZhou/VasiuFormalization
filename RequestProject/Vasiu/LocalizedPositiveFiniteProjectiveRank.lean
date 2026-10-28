import RequestProject.Vasiu.LocalizedGeneratorAllFrames
import RequestProject.Vasiu.IdentityDistinguishedFramedSupportCover
import RequestProject.Vasiu.OriginalSupportNativeStalkRank

/-! One produced base neighborhood works for every
positive pole order. These are native sections of the actual base-changed
family; no assertion yet identifies the original pushforward as locally free. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules ActualCech
variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  (A : AbelianSchemeCore (Spec (.of R))) [SmoothOfRelativeDimension 1 A.hom]

theorem exists_localized_positive_nativeTop_finite_projective_rank
    (s : Spec (.of R)) :
    ∃ V : (Spec (.of R)).affineOpens, s ∈ V.1 ∧
      let B := A.baseChange V.1.ι
      ∀ n : ℕ,
        Module.Finite Γ(V.1,⊤)
          Γ((pushforward B.hom).obj (B.identityDivisorModule (n+1)),⊤) ∧
        Module.FinitePresentation Γ(V.1,⊤)
          Γ((pushforward B.hom).obj (B.identityDivisorModule (n+1)),⊤) ∧
        Module.Projective Γ(V.1,⊤)
          Γ((pushforward B.hom).obj (B.identityDivisorModule (n+1)),⊤) ∧
        (∀ p : PrimeSpectrum Γ(V.1,⊤), Module.rankAtStalk
          Γ((pushforward B.hom).obj (B.identityDivisorModule (n+1)),⊤) p = n+1) := by
  classical
  obtain ⟨V,hs,O,η,z,hO,hη,hz,hall⟩ :=
    A.exists_localized_generator_all_frames_and_principalParts_bases s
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
  refine ⟨V,hs,?_⟩
  dsimp only
  intro n
  obtain ⟨⟨θ,hθ⟩,⟨b⟩⟩ := hall (n+1)
  obtain ⟨t,U,ξ,hU,hcover,hξ,hoff,hinter,hzero⟩ :=
    B.exists_identity_distinguished_finite_affine_framed_support_cover (n+1) O hO θ hθ
  have hpre : B.one ⁻¹ᵁ (U none).1 = ⊤ := by rw [hU]; exact hO
  obtain ⟨w⟩ := B.exists_principalPartsCechWitness 1 ⊤ (fun i => (U i).1)
    (fun _ => le_top) (fun i => (U i).2) z
  have hp := B.identityDivisor_positive_support_nativeTop_finite_projective
    O hO η hη z hz U hcover hpre w n
    (fun i Z hZ q => hzero i Z hZ (n+1) q) b
  refine ⟨hp.1,hp.2.1,hp.2.2,?_⟩
  intro p
  exact B.identityDivisor_support_nativeTop_rankAtStalk n
    O hO η hη z hz U hcover hpre
    (fun i Z hZ q => hzero i Z hZ (n+1) q) b ξ hξ p

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_localized_positive_nativeTop_finite_projective_rank

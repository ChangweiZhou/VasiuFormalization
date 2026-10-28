import RequestProject.Vasiu.OriginalFreeFlatCechRestriction
import RequestProject.Vasiu.LocalizedGeneratorAllFrames
import RequestProject.Vasiu.IdentityDistinguishedFramedSupportCover
import RequestProject.Vasiu.OriginalSupportNativeStalkRank
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules ActualCech

/-- Actual geometric input package; all maps, sheaves and the free object belong
to this ONE family. The Cech quotient is not misidentified with H1. -/
def HasFiniteFramedFlatCechAndFree {S : Scheme.{u}} (A : AbelianSchemeCore S) (n k : ℕ) : Prop :=
  ∃ (ι : Type u) (U : ι → A.carrier.affineOpens)
    (η : ∀ i, Γ(A.identityDivisorModule n,(U i).1)),
    Finite ι ∧ (⨆ i, (U i).1) = ⊤ ∧ (∀ i, IsFrameOn (η i) (U i).1) ∧
    Module.Flat Γ(S,⊤) (C1 A.hom (A.identityDivisorModule n) (fun i => (U i).1)) ∧
    Module.Flat Γ(S,⊤) (firstCokernel A.hom (A.identityDivisorModule n) (fun i => (U i).1)) ∧
    Nonempty ((pushforward A.hom).obj (A.identityDivisorModule n) ≅
      SheafOfModules.free (R := S.ringCatSheaf) (ULift.{u} (Fin k)))

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
    (A : AbelianSchemeCore (Spec (.of R))) [SmoothOfRelativeDimension 1 A.hom]

/-- The iterated family is EXPLICIT; no arbitrary identification with A on an
image open is made. Both free pushforward and flat framed Cech data are produced. -/
theorem exists_localized_free_flatCech_family (s : Spec (.of R)) (n : ℕ) :
    ∃ (V : (Spec (.of R)).affineOpens) (hs : s ∈ V.1),
      ∃ W : V.1.toScheme.affineOpens, (⟨s,hs⟩ : V.1.toScheme) ∈ W.1 ∧
        HasFiniteFramedFlatCechAndFree ((A.baseChange V.1.ι).baseChange W.1.ι) (n+1) (n+1) := by
  classical
  obtain ⟨V,hs,O,η,z,hO,hη,hz,hall⟩ :=
    A.exists_localized_generator_all_frames_and_principalParts_bases s
  let B := A.baseChange V.1.ι
  letI : IsAffine V.1.toScheme := V.2
  letI : IsLocallyNoetherian V.1.toScheme := isLocallyNoetherian_of_isOpenImmersion V.1.ι
  letI : IsNoetherianRing Γ(V.1,⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤,isAffineOpen_top V.1.toScheme⟩
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  letI : SmoothOfRelativeDimension 1 B.hom := by
    change SmoothOfRelativeDimension 1 (CategoryTheory.Limits.pullback.snd A.hom V.1.ι)
    exact MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1) A.hom V.1.ι inferInstance
  obtain ⟨⟨θ,hθ⟩,⟨b⟩⟩ := hall (n+1)
  obtain ⟨t,U,ξ,hU,hcover,hξ,hoff,hinter,hzero⟩ :=
    B.exists_identity_distinguished_finite_affine_framed_support_cover (n+1) O hO θ hθ
  have hpre : B.one ⁻¹ᵁ (U none).1 = ⊤ := by rw [hU]; exact hO
  have ho := fun i Z hZ q => hzero i Z hZ (n+1) q
  obtain ⟨w⟩ := B.exists_principalPartsCechWitness 1 ⊤ (fun i => (U i).1)
    (fun _ => le_top) (fun i => (U i).2) z
  have hp := B.identityDivisor_positive_support_nativeTop_finite_projective
    O hO η hη z hz U hcover hpre w n ho b
  letI : Module.Finite Γ(V.1,⊤)
      Γ((pushforward B.hom).obj (B.identityDivisorModule (n+1)),⊤) := hp.1
  letI : Module.Projective Γ(V.1,⊤)
      Γ((pushforward B.hom).obj (B.identityDivisorModule (n+1)),⊤) := hp.2.2
  letI : Module.Flat Γ(V.1,⊤) (C1 B.hom (B.identityDivisorModule (n+1)) (fun i => (U i).1)) :=
    (B.identityDivisor_support_C0_C1_flat (n+1) U ho hcover hpre b).2
  letI : Module.Flat Γ(V.1,⊤) (firstCokernel B.hom (B.identityDivisorModule (n+1)) (fun i => (U i).1)) :=
    B.identityDivisor_positive_support_firstCokernel_flat O hO η hη z hz U hcover hpre w n ho b
  have hr := B.identityDivisor_support_nativeTop_rankAtStalk n O hO η hη z hz U
    hcover hpre ho b ξ hξ (V.1.toScheme.toSpecΓ.base (⟨s,hs⟩ : V.1.toScheme))
  obtain ⟨W,hsW,U',ξ',hc',hξ',h1,hQ,he⟩ :=
    B.exists_identityDivisor_free_flatCech_restriction (n+1) (n+1)
      (⟨s,hs⟩ : V.1.toScheme) hr U hcover ξ hξ
  exact ⟨V,hs,W,hsW,Option t,U',ξ',inferInstance,hc',hξ',h1,hQ,he⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_localized_free_flatCech_family

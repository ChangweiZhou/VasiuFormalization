import RequestProject.Vasiu.LocalizedGeneratorAllFrames
import RequestProject.Vasiu.IdentityDistinguishedFramedSupportCover
import RequestProject.Vasiu.OriginalDivisorSupportPushforwardTop

/-! Produced single-neighborhood arbitrary affine
base change, retaining the actual original divisor iso, unit and pure tensors. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules

/-- Merely names the precise native comparison proposition, including its
actual effective-unit and global pure-tensor readbacks. -/
def PositiveNativeH0Comparison {S T : Scheme.{u}}
    (A : AbelianSchemeCore S) (g : T ⟶ S) (n : ℕ) : Prop :=
    let f := CategoryTheory.Limits.pullback.fst A.hom g
    let B := A.baseChange g
    letI : Algebra Γ(S,⊤) Γ(T,⊤) := (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
    ∃ J : (Scheme.Modules.pullback f).obj (A.identityDivisorModule (n+1)) ≅
        B.identityDivisorModule (n+1),
      Hom.app J.hom ⊤
        (Hom.app (pullbackEffectiveMap f (A.identityDivisorModule (n+1))
          (A.unitToIdentityDivisor (n+1))) ⊤ (1 : Γ(B.carrier,⊤))) =
        Hom.app (B.unitToIdentityDivisor (n+1)) ⊤ (1 : Γ(B.carrier,⊤)) ∧
      ∃ E : Γ(T,⊤) ⊗[Γ(S,⊤)]
          Γ((Scheme.Modules.pushforward A.hom).obj (A.identityDivisorModule (n+1)),⊤)
          ≃ₗ[Γ(T,⊤)]
          Γ((Scheme.Modules.pushforward B.hom).obj (B.identityDivisorModule (n+1)),⊤),
        ∀ (d : Γ(T,⊤))
          (s : Γ((Scheme.Modules.pushforward A.hom).obj (A.identityDivisorModule (n+1)),⊤)),
          E (d ⊗ₜ[Γ(S,⊤)] s) =
            B.hom.appTop.hom d • Hom.app J.hom ⊤
              (pullbackLocalSection f (s : Γ(A.identityDivisorModule (n+1),⊤)))

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  (A : AbelianSchemeCore (Spec (.of R))) [SmoothOfRelativeDimension 1 A.hom]

/-- One actual neighborhood V works for every positive order and EVERY affine
base change into V. No flatness or noetherian assumption on the target. -/
theorem exists_localized_positive_nativeH0_arbitrary_affine_baseChange
    (s : Spec (.of R)) :
    ∃ V : (Spec (.of R)).affineOpens, s ∈ V.1 ∧
      ∀ (n : ℕ) (T : Scheme.{u}) [IsAffine T] (g : T ⟶ V.1.toScheme),
        PositiveNativeH0Comparison (A.baseChange V.1.ι) g n := by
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
  intro n T _ g
  obtain ⟨⟨θ,hθ⟩,⟨b⟩⟩ := hall (n+1)
  obtain ⟨t,U,ξ,hU,hcover,hξ,hoff,hinter,hzero⟩ :=
    B.exists_identity_distinguished_finite_affine_framed_support_cover (n+1) O hO θ hθ
  have hpre : B.one ⁻¹ᵁ (U none).1 = ⊤ := by rw [hU]; exact hO
  exact B.exists_identityDivisor_support_pushforwardTop_equiv g n
    O hO η hη z hz U hcover hpre
    (fun i Z hZ q => hzero i Z hZ (n+1) q) b ξ hξ

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_localized_positive_nativeH0_arbitrary_affine_baseChange

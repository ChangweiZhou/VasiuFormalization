import RequestProject.Vasiu.OriginalOrderOneRelativeConstants
import RequestProject.Vasiu.IdentityDistinguishedFramedSupportCover
import RequestProject.Vasiu.OriginalPositiveFiniteProjectiveSections
import RequestProject.Vasiu.LocalizedPositiveArbitraryBaseChange

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules ActualCech
variable {S : Scheme.{u}} [IsAffine S] [IsNoetherianRing Γ(S,⊤)]
  (A : AbelianSchemeCore S) [SmoothOfRelativeDimension 1 A.hom]

/-- Normalize constants and retain all affine H0 comparisons from precisely
one supplied actual chart/generator/basis package. The support cover and
witness are produced here, not assumed. -/
theorem identityDivisor_orderOne_normalized_comparison_of_chart_basis
    (O : A.carrier.affineOpens) (hO : A.one ⁻¹ᵁ O.1 = ⊤)
    (η : Γ(A.identityDivisorModule 1,O.1)) (hη : IsFrameOn η O.1)
    (z : Γ(A.identityPrincipalPartsModule 1,⊤))
    (hz : (A.identityPrincipalPartsModule 1).presheaf.map (homOfLE le_top).op z =
      Hom.app (A.identityPrincipalPartsProjection 1) O.1 η)
    (b : Module.Basis (Fin 1) Γ(S,⊤)
      (baseSections A.hom (A.identityPrincipalPartsModule 1) ⊤)) :
    Function.Bijective (A.identityDivisorBaseConstants 1 ⊤) ∧
      ∀ (T : Scheme.{u}) [IsAffine T] (g : T ⟶ S), PositiveNativeH0Comparison A g 0 := by
  classical
  obtain ⟨κ,U,θ,hU,hcover,hθ,hoff,hinter,hzero⟩ :=
    A.exists_identity_distinguished_finite_affine_framed_support_cover 1 O hO η hη
  have hpre : A.one ⁻¹ᵁ (U none).1 = ⊤ := by rw [hU]; exact hO
  obtain ⟨w⟩ := A.exists_principalPartsCechWitness 1 ⊤ (fun i => (U i).1)
    (fun _ => le_top) (fun i => (U i).2) z
  have hp := A.identityDivisor_positive_support_nativeTop_finite_projective
    O hO η hη z hz U hcover hpre w 0
    (fun i Z hZ q => hzero i Z hZ 1 q) b
  letI : Module.Finite Γ(S,⊤)
      Γ((pushforward A.hom).obj (A.identityDivisorModule 1),⊤) := hp.1
  letI : Module.Projective Γ(S,⊤)
      Γ((pushforward A.hom).obj (A.identityDivisorModule 1),⊤) := hp.2.2
  have hcmp (T : Scheme.{u}) [IsAffine T] (g : T ⟶ S) :
      PositiveNativeH0Comparison A g 0 :=
    A.exists_identityDivisor_support_pushforwardTop_equiv g 0
      O hO η hη z hz U hcover hpre
      (fun i Z hZ q => hzero i Z hZ 1 q) b θ hθ
  exact ⟨A.identityDivisor_orderOne_relative_constants_bijective
    (fun K _ g => hcmp (Spec (.of K)) g),hcmp⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_orderOne_normalized_comparison_of_chart_basis

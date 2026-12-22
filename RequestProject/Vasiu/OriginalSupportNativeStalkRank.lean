import RequestProject.Vasiu.OriginalPositiveFiniteProjectiveSections
import RequestProject.Vasiu.OriginalSupportFieldPushforwardRank
import RequestProject.Vasiu.AffineCoefficientTensorFinrank

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
variable {S : Scheme.{u}} [IsAffine S] [IsNoetherianRing Γ(S,⊤)]
  (A : AbelianSchemeCore S) [SmoothOfRelativeDimension 1 A.hom]

theorem identityDivisor_support_nativeTop_rankAtStalk
    (n : ℕ)
    (O : A.carrier.affineOpens) (hO : A.one ⁻¹ᵁ O.1 = ⊤)
    (η : Γ(A.identityDivisorModule 1,O.1)) (hη : IsFrameOn η O.1)
    (z : Γ(A.identityPrincipalPartsModule 1,⊤))
    (hz : (A.identityPrincipalPartsModule 1).presheaf.map (homOfLE le_top).op z =
      Hom.app (A.identityPrincipalPartsProjection 1) O.1 η)
    {κ : Type u} [Fintype κ] (U : Option κ → A.carrier.affineOpens)
    (hcover : (⨆ i, (U i).1) = ⊤) (hpre : A.one ⁻¹ᵁ (U none).1 = ⊤)
    (hoff : ∀ (i : κ) (Z : A.carrier.Opens), Z ≤ (U (some i)).1 →
      ∀ z : Γ(A.identityPrincipalPartsModule (n+1),Z), z = 0)
    {τ : Type v} [Finite τ] (b : Module.Basis τ Γ(S,⊤)
      (ActualCech.baseSections A.hom (A.identityPrincipalPartsModule (n+1)) ⊤))
    (ξ : ∀ i, Γ(A.identityDivisorModule (n+1),(U i).1))
    (hξ : ∀ i, IsFrameOn (ξ i) (U i).1)
    (p : PrimeSpectrum Γ(S,⊤)) :
    Module.rankAtStalk
      Γ((pushforward A.hom).obj (A.identityDivisorModule (n+1)),⊤) p = n+1 := by
  classical
  let R := Γ(S,⊤)
  let M := Γ((pushforward A.hom).obj (A.identityDivisorModule (n+1)),⊤)
  let w : A.PrincipalPartsCechWitness 1 ⊤ (fun i => (U i).1) (fun _ => le_top) z :=
    Classical.choice (A.exists_principalPartsCechWitness 1 ⊤
      (fun i => (U i).1) (fun _ => le_top) (fun i => (U i).2) z)
  have hp := A.identityDivisor_positive_support_nativeTop_finite_projective
    O hO η hη z hz U hcover hpre w n hoff b
  letI : Module.Finite R M := hp.1
  letI : Module.Projective R M := hp.2.2
  letI : Module.Flat R M := inferInstance
  let K := p.asIdeal.ResidueField
  let g := affineCoefficientSpecMap S (CommRingCat.ofHom (algebraMap R K))
  have he := rankAtStalk_eq_actual_spec_tensor_finrank S M p
  exact he.trans (A.field_identityDivisor_support_pushforward_tensor_finrank
    g n O hO η hη z hz U hcover hpre hoff b ξ hξ)

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_support_nativeTop_rankAtStalk

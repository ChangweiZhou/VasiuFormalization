import RequestProject.Vasiu.OriginalDivisorSupportPushforwardTop
import RequestProject.Vasiu.OriginalFibrePositiveDivisorRank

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

theorem field_identityDivisor_support_pushforward_tensor_finrank
    {K : Type u} [Field K] (g : Spec (.of K) ⟶ S)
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
    {τ : Type v} (b : Module.Basis τ Γ(S,⊤)
      (ActualCech.baseSections A.hom (A.identityPrincipalPartsModule (n+1)) ⊤))
    (ξ : ∀ i, Γ(A.identityDivisorModule (n+1),(U i).1))
    (hξ : ∀ i, IsFrameOn (ξ i) (U i).1) :
    letI : Algebra Γ(S,⊤) Γ(Spec (.of K),⊤) :=
      (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
    Module.finrank Γ(Spec (.of K),⊤)
      (Γ(Spec (.of K),⊤) ⊗[Γ(S,⊤)]
        Γ((Scheme.Modules.pushforward A.hom).obj (A.identityDivisorModule (n+1)),⊤)) = n+1 := by
  letI : Algebra Γ(S,⊤) Γ(Spec (.of K),⊤) :=
    (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
  obtain ⟨J,hJ,E,hE⟩ := A.exists_identityDivisor_support_pushforwardTop_equiv
    g n O hO η hη z hz U hcover hpre hoff b ξ hξ
  exact E.finrank_eq.trans (A.fieldFibre_identityDivisor_positive_finrank g n)

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.field_identityDivisor_support_pushforward_tensor_finrank

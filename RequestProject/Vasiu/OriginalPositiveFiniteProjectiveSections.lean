import RequestProject.Vasiu.OriginalPositiveGlobalSectionsFlat
import RequestProject.Vasiu.IdentityDivisorNoetherianFiniteSections
import RequestProject.Vasiu.ActualCechPushforwardTop
import Mathlib.RingTheory.Flat.EquationalCriterion

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules ActualCech
variable {S : Scheme.{u}} [IsAffine S]
  (A : AbelianSchemeCore S) [SmoothOfRelativeDimension 1 A.hom]

/-- Native pushforward-top finiteness from an actual finite global PP basis,
with projectivity derived from proved global flatness. -/
theorem identityDivisor_nativeTop_finite_projective_of_global_flat
    [IsNoetherianRing Γ(S,⊤)] (n : ℕ) {τ : Type v} [Finite τ]
    (b : Module.Basis τ Γ(S,⊤)
      (baseSections A.hom (A.identityPrincipalPartsModule n) ⊤))
    [Module.Flat Γ(S,⊤) (baseSections A.hom (A.identityDivisorModule n) ⊤)] :
    Module.Finite Γ(S,⊤) Γ((pushforward A.hom).obj (A.identityDivisorModule n),⊤) ∧
    Module.FinitePresentation Γ(S,⊤) Γ((pushforward A.hom).obj (A.identityDivisorModule n),⊤) ∧
    Module.Projective Γ(S,⊤) Γ((pushforward A.hom).obj (A.identityDivisorModule n),⊤) := by
  letI : IsLocallyNoetherian S := isLocallyNoetherian_of_affine_cover
    (S := fun _ : Unit => (⟨⊤,isAffineOpen_top S⟩ : S.affineOpens))
    (by simp) (fun _ => inferInstance)
  letI := Module.Finite.of_basis b
  letI : Module.Finite Γ(S,⊤)
      Γ((pushforward A.hom).obj (A.identityPrincipalPartsModule n),⊤) :=
    Module.Finite.of_surjective
      (pushforwardTopSectionsEquiv A.hom (A.identityPrincipalPartsModule n)).toLinearMap
      (pushforwardTopSectionsEquiv A.hom (A.identityPrincipalPartsModule n)).surjective
  letI : Module.Finite Γ(S,⊤)
      Γ((pushforward A.hom).obj (A.identityDivisorModule n),⊤) :=
    A.identityDivisor_noetherian_finite_sections_of_principalParts n ⟨⊤,isAffineOpen_top S⟩
  letI : Module.FinitePresentation Γ(S,⊤)
      Γ((pushforward A.hom).obj (A.identityDivisorModule n),⊤) :=
    Module.finitePresentation_of_finite _ _
  letI : Module.Flat Γ(S,⊤)
      Γ((pushforward A.hom).obj (A.identityDivisorModule n),⊤) :=
    Module.Flat.of_linearEquiv
      (pushforwardTopSectionsEquiv A.hom (A.identityDivisorModule n)).symm
  exact ⟨inferInstance,inferInstance,Module.Flat.projective_of_finitePresentation⟩

theorem identityDivisor_positive_support_nativeTop_finite_projective
    [IsNoetherianRing Γ(S,⊤)]
    (O : A.carrier.affineOpens) (hO : A.one ⁻¹ᵁ O.1 = ⊤)
    (η : Γ(A.identityDivisorModule 1,O.1)) (hη : IsFrameOn η O.1)
    (z : Γ(A.identityPrincipalPartsModule 1,⊤))
    (hz : (A.identityPrincipalPartsModule 1).presheaf.map (homOfLE le_top).op z =
      Hom.app (A.identityPrincipalPartsProjection 1) O.1 η)
    {κ : Type u} [Fintype κ] (U : Option κ → A.carrier.affineOpens)
    (hcover : (⨆ i, (U i).1) = ⊤) (hpre : A.one ⁻¹ᵁ (U none).1 = ⊤)
    (w : A.PrincipalPartsCechWitness 1 ⊤ (fun i => (U i).1) (fun _ => le_top) z)
    (n : ℕ)
    (hoff : ∀ (i : κ) (Z : A.carrier.Opens), Z ≤ (U (some i)).1 →
      ∀ z : Γ(A.identityPrincipalPartsModule (n+1),Z), z = 0)
    {τ : Type v} [Finite τ] (b : Module.Basis τ Γ(S,⊤)
      (baseSections A.hom (A.identityPrincipalPartsModule (n+1)) ⊤)) :
    Module.Finite Γ(S,⊤) Γ((pushforward A.hom).obj (A.identityDivisorModule (n+1)),⊤) ∧
    Module.FinitePresentation Γ(S,⊤) Γ((pushforward A.hom).obj (A.identityDivisorModule (n+1)),⊤) ∧
    Module.Projective Γ(S,⊤) Γ((pushforward A.hom).obj (A.identityDivisorModule (n+1)),⊤) := by
  letI := A.identityDivisor_positive_support_globalSections_flat O hO η hη z hz
    U hcover hpre w n hoff b
  exact A.identityDivisor_nativeTop_finite_projective_of_global_flat (n+1) b
end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_nativeTop_finite_projective_of_global_flat
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_positive_support_nativeTop_finite_projective

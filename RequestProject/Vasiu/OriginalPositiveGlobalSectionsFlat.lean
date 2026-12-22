import RequestProject.Vasiu.OriginalPositiveCechCokernelFlat
import RequestProject.Vasiu.ActualCechGlobalSectionsFlat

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

theorem identityDivisor_positive_support_globalSections_flat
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
    {τ : Type v} (b : Module.Basis τ Γ(S,⊤)
      (baseSections A.hom (A.identityPrincipalPartsModule (n+1)) ⊤)) :
    Module.Flat Γ(S,⊤)
      (baseSections A.hom (A.identityDivisorModule (n+1)) ⊤) := by
  have hf := A.identityDivisor_support_C0_C1_flat (n+1) U hoff hcover hpre b
  letI := hf.1
  letI := hf.2
  letI := A.identityDivisor_positive_support_firstCokernel_flat O hO η hη z hz
    U hcover hpre w n hoff b
  exact globalSections_flat_of_flat_cokernel A.hom (A.identityDivisorModule (n+1))
    (fun i => (U i).1) hcover
end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_positive_support_globalSections_flat

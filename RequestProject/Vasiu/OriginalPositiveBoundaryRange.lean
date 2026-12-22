import RequestProject.Vasiu.OriginalBoundaryUniversalInjection
import RequestProject.Vasiu.OriginalPoleOrderWitness
import RequestProject.Vasiu.PrincipalPartsBoundaryWitnessIndependence
import RequestProject.Vasiu.OriginalPrincipalPartsLinearBoundary

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules ActualCech
variable {S : Scheme.{u}} [IsAffine S] [IsNoetherianRing Γ(S,⊤)]
  (A : AbelianSchemeCore S) [SmoothOfRelativeDimension 1 A.hom]
  (O : A.carrier.affineOpens) (hpre : A.one ⁻¹ᵁ O.1 = ⊤)
  (η : Γ(A.identityDivisorModule 1,O.1)) (hη : IsFrameOn η O.1)
  (z : Γ(A.identityPrincipalPartsModule 1,⊤))
  (hz : (A.identityPrincipalPartsModule 1).presheaf.map (homOfLE le_top).op z =
    Hom.app (A.identityPrincipalPartsProjection 1) O.1 η)
  {ι : Type u} [Fintype ι] (U : ι → A.carrier.affineOpens)
  (hcover : (⨆ i, (U i).1) = ⊤)
  (w : A.PrincipalPartsCechWitness 1 ⊤ (fun i => (U i).1) (fun _ => le_top) z)

include O hpre η hη hz hcover in
/-- Any linear boundary represented by genuine original witnesses has exactly
this primitive line. No desired target comparison or PP base change is input. -/
theorem principalParts_linear_boundary_range (n : ℕ)
    (δ : baseSections A.hom (A.identityPrincipalPartsModule (n+1)) ⊤ →ₗ[Γ(S,⊤)]
      firstCokernel A.hom
        (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules)
        (fun i => (U i).1))
    (hδ : ∀ p, ∃ v : A.PrincipalPartsCechWitness (n+1) ⊤
      (fun i => (U i).1) (fun _ => le_top) p,
      PrincipalPartsCechWitness.boundaryClass A v = δ p) :
    LinearMap.range δ = LinearMap.range (PrincipalPartsCechWitness.boundaryLine A w) := by
  let R := Γ(S,⊤)
  let M : A.carrier.Modules := SheafOfModules.unit A.carrier.ringCatSheaf
  let Ui := fun i => (U i).1
  let Q := firstCokernel A.hom M Ui
  let α := PrincipalPartsCechWitness.boundaryLine A w
  let β := PrincipalPartsCechWitness.boundaryQuotientDifferential A w
  have hβR : Function.Injective (β.rTensor R) :=
    (PrincipalPartsCechWitness.boundary_universally_injective A
      O hpre η hη z hz U hcover w R).2
  have hβ : Function.Injective β := by
    intro a b hab
    have ht : β.rTensor R (a ⊗ₜ[R] (1 : R)) =
        β.rTensor R (b ⊗ₜ[R] (1 : R)) := by
      change β a ⊗ₜ[R] (1 : R) = β b ⊗ₜ[R] (1 : R)
      exact congrArg (fun x => x ⊗ₜ[R] (1 : R)) hab
    have he := congrArg (TensorProduct.rid R (Q ⧸ LinearMap.range α)) (hβR ht)
    simpa using! he
  apply le_antisymm
  · rintro q ⟨p,rfl⟩
    obtain ⟨v,hv⟩ := hδ p
    have hzq : (LinearMap.range α).mkQ (δ p) = 0 := by
      apply hβ
      rw [map_zero]
      change firstCokernelDifferential A.hom M Ui (δ p) = 0
      rw [← hv]
      exact PrincipalPartsCechWitness.firstCokernelDifferential_boundaryClass A v
    exact (LinearMap.exact_map_mkQ_range α (δ p)).mp hzq
  · rintro q ⟨r,rfl⟩
    obtain ⟨w',hlift,hover,hclass⟩ := PrincipalPartsCechWitness.exists_poleOrder A n w
    let p : baseSections A.hom (A.identityPrincipalPartsModule (n+1)) ⊤ := Hom.app (A.identityPrincipalPartsPoleOrderMap n) ⊤ z
    obtain ⟨v,hv⟩ := hδ p
    have hp : δ p = PrincipalPartsCechWitness.boundaryClass A w :=
      hv.symm.trans ((PrincipalPartsCechWitness.boundaryClass_eq A v w').trans hclass)
    refine ⟨r • p,?_⟩
    rw [_root_.map_smul,hp]
    rfl

include O hpre η hη hz hcover in
/-- Actual global PP basis supplies the linear map; the previous theorem
identifies its image with the checked flat-quotient primitive line. -/
theorem exists_positive_principalParts_linear_boundary_range (n : ℕ) {κ : Type v}
    (b : Module.Basis κ Γ(S,⊤)
      (baseSections A.hom (A.identityPrincipalPartsModule (n+1)) ⊤)) :
    ∃ δ : baseSections A.hom (A.identityPrincipalPartsModule (n+1)) ⊤ →ₗ[Γ(S,⊤)]
      firstCokernel A.hom
        (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules)
        (fun i => (U i).1),
      (∀ p, ∃ v : A.PrincipalPartsCechWitness (n+1) ⊤
        (fun i => (U i).1) (fun _ => le_top) p,
        PrincipalPartsCechWitness.boundaryClass A v = δ p) ∧
      LinearMap.range δ = LinearMap.range (PrincipalPartsCechWitness.boundaryLine A w) ∧
      (∀ p, δ p = 0 ↔ ∃ s : Γ(A.identityDivisorModule (n+1),⊤),
        Hom.app (A.identityPrincipalPartsProjection (n+1)) ⊤ s = p) := by
  obtain ⟨δ,hδ,hker,hcycle⟩ := A.exists_principalParts_linear_boundary (n+1)
    (fun i => (U i).1) (fun i => (U i).2) hcover b
  exact ⟨δ,hδ,A.principalParts_linear_boundary_range O hpre η hη z hz U hcover w n δ hδ,hker⟩

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.principalParts_linear_boundary_range

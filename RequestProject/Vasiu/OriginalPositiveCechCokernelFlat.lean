import RequestProject.Vasiu.OriginalPrincipalPartsSupportRows
import RequestProject.Vasiu.OriginalPrincipalPartsLinearLifts
import RequestProject.Vasiu.OriginalPositiveBoundaryRange
import RequestProject.Vasiu.CokernelBoundaryShortExact
import RequestProject.Vasiu.FlatSplitExtension

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual support-cover positive-divisor terms and first
cokernel are flat. The first cokernel is NOT identified with H1. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules ActualCech
variable {S : Scheme.{u}} [IsAffine S]
  (A : AbelianSchemeCore S) [SmoothOfRelativeDimension 1 A.hom]

/-- Both actual term rows split because the actual global PP module has a basis. -/
theorem identityDivisor_support_C0_C1_flat (n : ℕ)
    {κ : Type u} [Fintype κ] (U : Option κ → A.carrier.affineOpens)
    (hoff : ∀ (i : κ) (Z : A.carrier.Opens), Z ≤ (U (some i)).1 →
      ∀ z : Γ(A.identityPrincipalPartsModule n,Z), z = 0)
    (hcover : (⨆ i, (U i).1) = ⊤) (hpre : A.one ⁻¹ᵁ (U none).1 = ⊤)
    {τ : Type v} (b : Module.Basis τ Γ(S,⊤)
      (baseSections A.hom (A.identityPrincipalPartsModule n) ⊤)) :
    Module.Flat Γ(S,⊤) (C0 A.hom (A.identityDivisorModule n) (fun i => (U i).1)) ∧
    Module.Flat Γ(S,⊤) (C1 A.hom (A.identityDivisorModule n) (fun i => (U i).1)) := by
  letI := Module.Free.of_basis b
  letI := A.structuralUnit_C0_flat U
  letI := A.structuralUnit_C1_flat U
  obtain ⟨hi0,hi1,he0,he1,hp0,hp1,hcomm,hzero⟩ :=
    A.identityPrincipalParts_support_rows n (fun i => (U i).1) hoff hcover hpre
      (fun i => (U i).2) (fun i j => A.identityDivisor_affine_intersection (U i) (U j))
  exact ⟨flat_of_shortExact_projective_right _ _ hi0 he0 hp0,
    flat_of_shortExact_projective_right _ _ hi1 he1 hp1⟩

/-- The actual positive first cokernel is an extension of global PP by the
quotient of the structural first cokernel by its primitive boundary line. -/
theorem identityDivisor_positive_support_firstCokernel_flat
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
      (firstCokernel A.hom (A.identityDivisorModule (n+1)) (fun i => (U i).1)) := by
  classical
  let R := Γ(S,⊤)
  let W := fun i => (U i).1
  let M : A.carrier.Modules := SheafOfModules.unit A.carrier.ringCatSheaf
  let L := A.identityDivisorModule (n+1)
  let P := baseSections A.hom (A.identityPrincipalPartsModule (n+1)) ⊤
  let i0 := mapZero A.hom W (A.unitToIdentityDivisor (n+1))
  let i1 := mapOne A.hom W (A.unitToIdentityDivisor (n+1))
  let E0 := A.identityPrincipalPartsSupportC0Equiv (n+1) W hoff hcover
  let E1 := A.identityPrincipalPartsSupportC1Equiv (n+1) W hoff hpre
  let p0 := E0.symm.toLinearMap.comp (mapZero A.hom W (A.identityPrincipalPartsProjection (n+1)))
  let p1 := E1.symm.toLinearMap.comp (mapOne A.hom W (A.identityPrincipalPartsProjection (n+1)))
  obtain ⟨hi0,hi1,he0,he1,hp0,hp1,hcomm,hzero⟩ :=
    A.identityPrincipalParts_support_rows (n+1) W hoff hcover hpre
      (fun i => (U i).2) (fun i j => A.identityDivisor_affine_intersection (U i) (U j))
  obtain ⟨t,c,ht,hc,hcycle,hw⟩ := A.exists_principalParts_linear_lifts
    (n+1) W (fun i => (U i).2) b
  have hpt : p0.comp t = LinearMap.id := by
    apply LinearMap.ext
    intro p
    change E0.symm (mapZero A.hom W (A.identityPrincipalPartsProjection (n+1)) (t p)) = p
    exact (congrArg E0.symm (LinearMap.congr_fun ht p)).trans (E0.symm_apply_apply p)
  let δ := (LinearMap.range (differential A.hom M W)).mkQ.comp c
  have hrange : LinearMap.range δ =
      LinearMap.range (PrincipalPartsCechWitness.boundaryLine A w) := by
    apply A.principalParts_linear_boundary_range O hO η hη z hz U hcover w n δ
    intro p
    obtain ⟨v,hl,hc,hv⟩ := hw p
    exact ⟨v,hv⟩
  have hflat : Module.Flat R ((firstCokernel A.hom M W) ⧸ LinearMap.range δ) := by
    rw [hrange]
    exact (PrincipalPartsCechWitness.boundary_quotients_flat A
      O hO η hη z hz U hcover w).1
  letI := hflat
  letI := Module.Free.of_basis b
  obtain ⟨j,ρ,hj,he,hρ,hjread,hρread⟩ := exists_cokernel_boundary_shortExact
    i0 p0 i1 p1 (differential A.hom M W) (differential A.hom L W)
    he0 he1 hi1 hp1 hcomm hzero t hpt c hc.symm
  exact flat_of_shortExact_projective_right j ρ hj he hρ

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_support_C0_C1_flat
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_positive_support_firstCokernel_flat

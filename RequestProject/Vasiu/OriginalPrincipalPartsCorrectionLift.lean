import RequestProject.Vasiu.OriginalPositiveBoundaryRange

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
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

include O hpre η hη hz hcover w in
/-- No leading-coefficient or H1-vanishing hypothesis occurs here: the actual
witness boundary is removed by the actual pole-order PP map. -/
theorem exists_identityDivisor_global_lift_after_orderOne_correction
    (n : ℕ) {κ : Type v}
    (b : Module.Basis κ Γ(S,⊤)
      (baseSections A.hom (A.identityPrincipalPartsModule (n+1)) ⊤))
    (p : baseSections A.hom (A.identityPrincipalPartsModule (n+1)) ⊤) :
    ∃ (r : Γ(S,⊤)) (s : Γ(A.identityDivisorModule (n+1),⊤)),
      Hom.app (A.identityPrincipalPartsProjection (n+1)) ⊤ s =
        p - r • (show baseSections A.hom (A.identityPrincipalPartsModule (n+1)) ⊤ from
          Hom.app (A.identityPrincipalPartsPoleOrderMap n) ⊤ z) := by
  obtain ⟨δ,hδ,hrange,hker⟩ := A.exists_positive_principalParts_linear_boundary_range
    O hpre η hη z hz U hcover w n b
  let p1 : baseSections A.hom (A.identityPrincipalPartsModule (n+1)) ⊤ :=
    Hom.app (A.identityPrincipalPartsPoleOrderMap n) ⊤ z
  obtain ⟨w1,hlift,hover,hclass⟩ := PrincipalPartsCechWitness.exists_poleOrder A n w
  obtain ⟨v,hv⟩ := hδ p1
  have hp1 : δ p1 = PrincipalPartsCechWitness.boundaryClass A w :=
    hv.symm.trans ((PrincipalPartsCechWitness.boundaryClass_eq A v w1).trans hclass)
  have hp : δ p ∈ LinearMap.range (PrincipalPartsCechWitness.boundaryLine A w) := by
    rw [← hrange]
    exact ⟨p,rfl⟩
  obtain ⟨r,hr⟩ := hp
  have hr' : δ p = r • δ p1 := by
    rw [hp1]
    exact hr.symm
  have hzero : δ (p-r•p1) = 0 := by
    rw [_root_.map_sub,_root_.map_smul,← hr',sub_self]
  obtain ⟨s,hs⟩ := (hker (p-r•p1)).mp hzero
  exact ⟨r,s,hs⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_identityDivisor_global_lift_after_orderOne_correction

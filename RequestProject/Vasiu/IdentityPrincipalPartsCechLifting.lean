import RequestProject.Vasiu.IdentityPrincipalPartsOverlapDifference
import RequestProject.Reuse.AnthropicAffineSectionBases

/-! # Actual two-open Cech criterion for lifting principal parts

A global principal part with specified original local lifts has a global
positive-divisor lift if and only if their literal overlap difference is a
coboundary of original regular functions. No vanishing of this obstruction
is assumed or asserted.
-/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace VasiuICM.AbelianSchemeCore

variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

private theorem projection_restrict (n : ℕ) (U V : A.carrier.Opens) (hVU : V ≤ U)
    (z : Γ(A.identityDivisorModule n, U)) :
    Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) V
      ((A.identityDivisorModule n).presheaf.map (homOfLE hVU).op z) =
    (A.identityPrincipalPartsModule n).presheaf.map (homOfLE hVU).op
      (Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) U z) :=
  ConcreteCategory.congr_hom
    ((Scheme.Modules.Hom.mapPresheaf (A.identityPrincipalPartsProjection n)).naturality
      (homOfLE hVU).op) z

private theorem unit_restrict (n : ℕ) (U V : A.carrier.Opens) (hVU : V ≤ U)
    (a : Γ(A.carrier, U)) :
    Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) V
      (A.carrier.presheaf.map (homOfLE hVU).op a) =
    (A.identityDivisorModule n).presheaf.map (homOfLE hVU).op
      (Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) U a) :=
  ConcreteCategory.congr_hom
    ((Scheme.Modules.Hom.mapPresheaf (A.unitToIdentityDivisor n)).naturality
      (homOfLE hVU).op) a

private theorem projection_unit (n : ℕ) (U : A.carrier.Opens) (a : Γ(A.carrier, U)) :
    Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) U
      (Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) U a) = 0 := by
  have h := congrArg (fun f => Scheme.Modules.Hom.app f U)
    (cokernel.condition (A.unitToIdentityDivisor n))
  exact ConcreteCategory.congr_hom h a

theorem identityPrincipalParts_lift_iff_cech_coboundary
    (n : ℕ) (T U V : A.carrier.Opens)
    (hUT : U ≤ T) (hVT : V ≤ T) (hcover : T ≤ U ⊔ V)
    (z : Γ(A.identityPrincipalPartsModule n, T))
    (x : Γ(A.identityDivisorModule n, U)) (y : Γ(A.identityDivisorModule n, V))
    (hx : Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) U x =
      (A.identityPrincipalPartsModule n).presheaf.map (homOfLE hUT).op z)
    (hy : Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) V y =
      (A.identityPrincipalPartsModule n).presheaf.map (homOfLE hVT).op z) :
    (∃ w : Γ(A.identityDivisorModule n, T),
      Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) T w = z) ↔
    ∃ (a : Γ(A.carrier, U)) (b : Γ(A.carrier, V)),
      (A.identityDivisorModule n).presheaf.map (homOfLE inf_le_left).op x -
        (A.identityDivisorModule n).presheaf.map (homOfLE inf_le_right).op y =
      Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) (U ⊓ V)
        (A.carrier.presheaf.map (homOfLE inf_le_left).op a -
          A.carrier.presheaf.map (homOfLE inf_le_right).op b) := by
  let L := A.identityDivisorModule n
  let P := A.identityPrincipalPartsModule n
  constructor
  · rintro ⟨w, hw⟩
    have hxw : Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) U x =
        Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) U
          (L.presheaf.map (homOfLE hUT).op w) := by
      rw [projection_restrict, hw]
      exact hx
    have hyw : Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) V y =
        Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) V
          (L.presheaf.map (homOfLE hVT).op w) := by
      rw [projection_restrict, hw]
      exact hy
    obtain ⟨a, ha, _⟩ := A.identityPrincipalParts_unique_lift_difference n U x _ hxw
    obtain ⟨b, hb, _⟩ := A.identityPrincipalParts_unique_lift_difference n V y _ hyw
    refine ⟨a, b, ?_⟩
    rw [map_sub, unit_restrict, unit_restrict, ha, hb, map_sub, map_sub]
    rw [Scheme.Modules.RGlue.res_res, Scheme.Modules.RGlue.res_res]
    abel
  · rintro ⟨a, b, hab⟩
    let x' : Γ(L, U) := x - Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) U a
    let y' : Γ(L, V) := y - Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) V b
    have hxy : L.presheaf.map (homOfLE (show U ⊓ V ≤ U from inf_le_left)).op x' =
        L.presheaf.map (homOfLE (show U ⊓ V ≤ V from inf_le_right)).op y' := by
      apply sub_eq_zero.mp
      change L.presheaf.map (homOfLE inf_le_left).op (x - _) -
        L.presheaf.map (homOfLE inf_le_right).op (y - _) = 0
      rw [map_sub, map_sub, ← unit_restrict, ← unit_restrict]
      rw [show (L.presheaf.map (homOfLE inf_le_left).op x -
          Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) (U ⊓ V)
            (A.carrier.presheaf.map (homOfLE inf_le_left).op a)) -
          (L.presheaf.map (homOfLE inf_le_right).op y -
            Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) (U ⊓ V)
              (A.carrier.presheaf.map (homOfLE inf_le_right).op b)) =
        (L.presheaf.map (homOfLE inf_le_left).op x -
          L.presheaf.map (homOfLE inf_le_right).op y) -
          (Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) (U ⊓ V)
            (A.carrier.presheaf.map (homOfLE inf_le_left).op a) -
            Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) (U ⊓ V)
              (A.carrier.presheaf.map (homOfLE inf_le_right).op b)) by abel]
      rw [← map_sub, hab, sub_self]
    let F : TopCat.Sheaf Ab A.carrier := ⟨L.presheaf, L.isSheaf⟩
    let cover : Bool → A.carrier.Opens := fun i => match i with | false => U | true => V
    have hle (i : Bool) : cover i ≤ T := by cases i; exact hUT; exact hVT
    have hcov : T ≤ ⨆ i, cover i := by
      intro p hp
      rcases hcover hp with h | h
      · exact Opens.mem_iSup.mpr ⟨false, h⟩
      · exact Opens.mem_iSup.mpr ⟨true, h⟩
    let t (i : Bool) : Γ(L, cover i) := match i with | false => x' | true => y'
    have ht : TopCat.Presheaf.IsCompatible F.1 cover t := by
      intro i j
      cases i <;> cases j
      · rfl
      · exact hxy
      · have hrev := congrArg (L.presheaf.map
          (homOfLE (show V ⊓ U ≤ U ⊓ V from le_inf inf_le_right inf_le_left)).op) hxy
        simpa only [Scheme.Modules.RGlue.res_res] using! hrev.symm
      · rfl
    obtain ⟨w, hw, _⟩ := F.existsUnique_gluing' cover T
      (fun i => homOfLE (hle i)) hcov t ht
    refine ⟨w, ?_⟩
    let G : TopCat.Sheaf Ab A.carrier := ⟨P.presheaf, P.isSheaf⟩
    apply G.eq_of_locally_eq' cover T (fun i => homOfLE (hle i)) hcov
    intro i
    have hn := projection_restrict A n T (cover i) (hle i) w
    rw [hw i] at hn
    cases i
    · change P.presheaf.map (homOfLE hUT).op _ = _
      rw [← hn]
      change Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) U
        (x - Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) U a) = _
      rw [map_sub, projection_unit, sub_zero]
      exact hx
    · change P.presheaf.map (homOfLE hVT).op _ = _
      rw [← hn]
      change Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) V
        (y - Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) V b) = _
      rw [map_sub, projection_unit, sub_zero]
      exact hy

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.identityPrincipalParts_lift_iff_cech_coboundary

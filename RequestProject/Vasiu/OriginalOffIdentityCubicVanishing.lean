import RequestProject.Vasiu.OriginalFilteredScalarOffIdentity
import RequestProject.Vasiu.OriginalOrderThreeFrameCoordinates
import RequestProject.Vasiu.FilteredWeierstrassCubic

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

/-- The actual pole inclusion does not change coordinates in the effective
unit frames on any open disjoint from the identity. -/
theorem identityDivisor_orderMap_unitFrame_coordinate
    {m n : ℕ} (h : m ≤ n) (W : A.carrier.Opens)
    (hW : ∀ p ∈ W, p ∉ Set.range A.one.base)
    (s : Γ(A.identityDivisorModule m,W)) :
    (frameSelfEquiv (Hom.app (A.unitToIdentityDivisor n) W (1 : Γ(A.carrier,W)))
      (A.identityDivisor_unit_section_frame_off_identity n W hW)).symm
      (Hom.app (A.identityDivisorOrderMap h) W s) =
    (frameSelfEquiv (Hom.app (A.unitToIdentityDivisor m) W (1 : Γ(A.carrier,W)))
      (A.identityDivisor_unit_section_frame_off_identity m W hW)).symm s := by
  let η (k : ℕ) := Hom.app (A.unitToIdentityDivisor k) W (1 : Γ(A.carrier,W))
  let e (k : ℕ) := frameSelfEquiv (η k)
    (A.identityDivisor_unit_section_frame_off_identity k W hW)
  have hun : Hom.app (A.identityDivisorOrderMap h) W (η m) = η n :=
    congrArg (fun φ : (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules) ⟶
      A.identityDivisorModule n => Hom.app φ W (1 : Γ(A.carrier,W)))
      (A.unitToIdentityDivisor_comp_orderMap h)
  apply (e n).injective
  rw [LinearEquiv.apply_symm_apply]
  have hh := congrArg (Hom.app (A.identityDivisorOrderMap h) W)
    ((e m).apply_symm_apply s)
  change Hom.app (A.identityDivisorOrderMap h) W (((e m).symm s) • η m) = _ at hh
  rw [Hom.app_smul,hun] at hh
  exact hh.symm

/-- The SAME fixed-coefficient relation vanishes in the actual canonical
unit-frame projective coordinates on the whole off-identity open. No affine
refinement or independent choice of coefficients is used. -/
theorem identityDivisor_offIdentity_native_cubic_vanishing
    (W : A.carrier.Opens) (hW : ∀ p ∈ W, p ∉ Set.range A.one.base)
    (x : Γ((pushforward A.hom).obj (A.identityDivisorModule 2),⊤))
    (y : Γ((pushforward A.hom).obj (A.identityDivisorModule 3),⊤))
    (a1 a2 a3 a4 a6 : Γ(S,⊤))
    (hrel : A.IdentityDivisorFilteredRelation x y a1 a2 a3 a4 a6) :
    MvPolynomial.eval₂Hom (W.ι ≫ A.hom).appTop.hom
      (framedThreeSectionCoordinates (A.identityDivisorModule 3)
        (A.identityDivisorOrderThreeSections x y) W
        (Hom.app (A.unitToIdentityDivisor 3) W (1 : Γ(A.carrier,W)))
        (A.identityDivisor_unit_section_frame_off_identity 3 W hW))
      (filteredWeierstrassCubic a1 a2 a3 a4 a6) = 0 := by
  let η (n : ℕ) := Hom.app (A.unitToIdentityDivisor n) W (1 : Γ(A.carrier,W))
  let hη (n : ℕ) := A.identityDivisor_unit_section_frame_off_identity n W hW
  let X := (frameSelfEquiv (η 2) (hη 2)).symm
    ((A.identityDivisorModule 2).presheaf.map (homOfLE le_top).op x)
  let Y := (frameSelfEquiv (η 3) (hη 3)).symm
    ((A.identityDivisorModule 3).presheaf.map (homOfLE le_top).op y)
  let ρ := (A.hom.appLE ⊤ W (by simp)).hom
  let σ := (openRestrictionCoefficientIso W).inv.hom
  let s := A.identityDivisorOrderThreeSections x y
  have hscalar := A.identityDivisor_filtered_scalar_relation_off_identity W hW x y
    a1 a2 a3 a4 a6 hrel
  have hr : Y*Y - X*(X*X) = ρ a6*1^6 + ρ a4*1^4*X + ρ a3*1^3*Y +
      ρ a2*1^2*(X*X) + ρ a1*1*(X*Y) := by
    simpa only [pow_succ,pow_zero,mul_one,one_mul,mul_assoc] using! hscalar
  have hz := filteredWeierstrassCubic_eval_from_filtered_relation ρ a1 a2 a3 a4 a6
    (1 : Γ(A.carrier,W)) X Y hr
  have hz' := congrArg σ hz
  rw [MvPolynomial.map_eval₂Hom,map_zero] at hz'
  have hs : (W.ι ≫ A.hom).appTop.hom = σ.comp ρ :=
    congrArg (fun k => k.hom) (open_chart_structural_appTop A.hom W)
  have h0 : (A.identityDivisorModule 3).presheaf.map (homOfLE le_top).op (s 0) = η 3 := by
    simpa only [s,identityDivisorOrderThreeSections,if_pos rfl] using!
      A.identityDivisor_unit_global_restrict 3 W
  have h1 : (A.identityDivisorModule 3).presheaf.map (homOfLE le_top).op (s 1) =
      Hom.app (A.identityDivisorOrderMap (show 2 ≤ 3 by decide)) W
        ((A.identityDivisorModule 2).presheaf.map (homOfLE le_top).op x) := by
    simpa only [s,identityDivisorOrderThreeSections,if_neg (by decide : (1 : Fin 3) ≠ 0),
      if_pos rfl] using! A.identityDivisorBaseOrderMap_restrict (show 2 ≤ 3 by decide) x W
  have hc : framedThreeSectionCoordinates (A.identityDivisorModule 3) s W (η 3) (hη 3) =
      (fun i => σ (![1^3,1*X,Y] i)) := by
    funext i
    fin_cases i
    · change framedThreeSectionCoordinates (A.identityDivisorModule 3) s W (η 3) (hη 3) 0 = σ (1^3)
      rw [one_pow,map_one]
      exact framedThreeSectionCoordinates_normalized (A.identityDivisorModule 3) s W (η 3) (hη 3) 0 h0
    · change σ ((frameSelfEquiv (η 3) (hη 3)).symm
        ((A.identityDivisorModule 3).presheaf.map (homOfLE le_top).op (s 1))) = σ (1 * X)
      rw [h1,one_mul]
      exact congrArg σ (A.identityDivisor_orderMap_unitFrame_coordinate
        (show 2 ≤ 3 by decide) W hW _)
    · rfl
  rw [hs,hc]
  exact hz'

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_offIdentity_native_cubic_vanishing

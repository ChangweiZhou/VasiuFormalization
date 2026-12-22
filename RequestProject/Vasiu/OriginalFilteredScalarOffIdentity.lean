import RequestProject.Vasiu.OriginalFilteredRelationRestriction
import RequestProject.Vasiu.IdentityDivisorOffIdentityFrame
import RequestProject.Vasiu.OriginalDivisorLeadingProduct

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

/-- On ANY open disjoint from the identity, evaluate the SAME original
fixed-coefficient relation in the canonical effective-unit frames. No affine
refinement, ideal-power frame production, or new coefficient choice is used. -/
theorem identityDivisor_filtered_scalar_relation_off_identity
    (W : A.carrier.Opens) (hW : ∀ p ∈ W, p ∉ Set.range A.one.base)
    (x : Γ((pushforward A.hom).obj (A.identityDivisorModule 2),⊤))
    (y : Γ((pushforward A.hom).obj (A.identityDivisorModule 3),⊤))
    (a1 a2 a3 a4 a6 : Γ(S,⊤))
    (hrel : A.IdentityDivisorFilteredRelation x y a1 a2 a3 a4 a6) :
    let η (n : ℕ) := Hom.app (A.unitToIdentityDivisor n) W (1 : Γ(A.carrier,W))
    let hη (n : ℕ) := A.identityDivisor_unit_section_frame_off_identity n W hW
    let X := (frameSelfEquiv (η 2) (hη 2)).symm
      ((A.identityDivisorModule 2).presheaf.map (homOfLE le_top).op x)
    let Y := (frameSelfEquiv (η 3) (hη 3)).symm
      ((A.identityDivisorModule 3).presheaf.map (homOfLE le_top).op y)
    let ρ := (A.hom.appLE ⊤ W (by simp)).hom
    Y^2 - X^3 = (((ρ a6 + ρ a4 * X) + ρ a3 * Y) + ρ a2 * X^2) + ρ a1 * (X*Y) := by
  let η (n : ℕ) := Hom.app (A.unitToIdentityDivisor n) W (1 : Γ(A.carrier,W))
  let hη (n : ℕ) := A.identityDivisor_unit_section_frame_off_identity n W hW
  let F (n : ℕ) := (frameSelfEquiv (η n) (hη n)).symm
  have hu (n : ℕ) : F n (η n) = 1 := by
    change (frameSelfEquiv (η n) (hη n)).symm (η n) = 1
    apply (frameSelfEquiv (η n) (hη n)).injective
    rw [LinearEquiv.apply_symm_apply]
    change η n = (1 : Γ(A.carrier,W)) • η n
    exact (one_smul _ _).symm
  have hp (m n : ℕ) (s : Γ(A.identityDivisorModule m,W))
      (z : Γ(A.identityDivisorModule n,W)) :
      F (m+n) ((A.identityDivisorBilinearProduct m n).app W le_top s z) = F m s * F n z := by
    apply A.identityDivisor_product_frameCoordinates m n W (1 : Γ(A.carrier,W))
      (one_mem _) (η m) (hη m) (η n) (hη n) (η (m+n)) (hη (m+n))
    all_goals simp only [one_pow,one_smul]; rfl
  have ho {m n : ℕ} (h : m ≤ n) (s : Γ(A.identityDivisorModule m,W)) :
      F n (Hom.app (A.identityDivisorOrderMap h) W s) = F m s := by
    have hun : Hom.app (A.identityDivisorOrderMap h) W (η m) = η n :=
      congrArg (fun φ : (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules) ⟶
        A.identityDivisorModule n => Hom.app φ W (1 : Γ(A.carrier,W)))
        (A.unitToIdentityDivisor_comp_orderMap h)
    have hh := congrArg (fun q => F n (Hom.app (A.identityDivisorOrderMap h) W q))
      ((frameSelfEquiv (η m) (hη m)).apply_symm_apply s)
    change F n (Hom.app (A.identityDivisorOrderMap h) W ((F m s) • η m)) =
      F n (Hom.app (A.identityDivisorOrderMap h) W s) at hh
    rw [Hom.app_smul,hun,_root_.map_smul,hu,smul_eq_mul,mul_one] at hh
    exact hh.symm
  have hl := A.identityDivisor_filtered_relation_restrict W x y a1 a2 a3 a4 a6 hrel
  dsimp only [IdentityDivisorLocalFilteredRelation] at hl
  have hu6 : F 6 (Hom.app (A.unitToIdentityDivisor 6) W (1 : Γ(A.carrier,W))) = 1 := hu 6
  have hh := congrArg (F 6) hl
  simp only [map_sub,map_add,_root_.map_smul,smul_eq_mul,ho,hu6] at hh
  rw [hp 3 3,hp 2 4] at hh
  simp only [hp 2 2,hp 2 3,mul_one] at hh
  dsimp only [F] at hh
  simpa only [pow_succ,pow_zero,mul_one,one_mul,mul_assoc] using! hh

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_filtered_scalar_relation_off_identity

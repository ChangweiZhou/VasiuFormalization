import RequestProject.Vasiu.OriginalMatchedCartierEquationCover
import RequestProject.Vasiu.MatchedRegularEquationPullbackFrames
import RequestProject.Vasiu.MatchedEffectiveSectionIso
import RequestProject.Vasiu.IdentityDivisorMono
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual positive identity-divisor pullback
comparison, for arbitrary base change. The matched Cartier cover is produced
rather than assumed. The comparison preserves the original effective section.
This is sheaf pullback, NOT pushforward base change or relative H0 finiteness. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
namespace VasiuICM
open Scheme.Modules

private theorem restrict_unit_image_one {X : Scheme.{u}} {M : X.Modules}
    (μ : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ M) (O : X.Opens) :
    M.presheaf.map (homOfLE (show O ≤ ⊤ from le_top)).op
      (Hom.app μ ⊤ (1 : Γ(X,⊤))) = Hom.app μ O (1 : Γ(X,O)) := by
  have hn := AnthropicModuleFrameIsomorphism.app_map μ
    (show O ≤ ⊤ from le_top) (1 : Γ(X,⊤))
  have hres : (Scheme.Modules.presheaf (SheafOfModules.unit X.ringCatSheaf : X.Modules)).map
      (homOfLE (show O ≤ ⊤ from le_top)).op (1 : Γ(X,⊤)) = (1 : Γ(X,O)) := by
    change X.presheaf.map (homOfLE (show O ≤ ⊤ from le_top)).op (1 : Γ(X,⊤)) = _
    exact map_one _
  rw [hres] at hn
  exact hn.symm

namespace AbelianSchemeCore
variable {S T : Scheme.{u}} (A : AbelianSchemeCore S)
    [SmoothOfRelativeDimension 1 A.hom] (g : T ⟶ S)

/-- Sheaf-level pullback of the original divisor, preserving its effective section.
All local Cartier equations and all transition agreements are produced. -/
theorem exists_identityDivisor_pullback_iso (n : ℕ) :
    ∃ E : (Scheme.Modules.pullback (CategoryTheory.Limits.pullback.fst A.hom g)).obj
          (A.identityDivisorModule n) ≅ (A.baseChange g).identityDivisorModule n,
      Hom.app E.hom ⊤
        (Hom.app (pullbackEffectiveMap (CategoryTheory.Limits.pullback.fst A.hom g)
          (A.identityDivisorModule n) (A.unitToIdentityDivisor n)) ⊤
            (1 : Γ((A.baseChange g).carrier,⊤))) =
      Hom.app ((A.baseChange g).unitToIdentityDivisor n) ⊤
        (1 : Γ((A.baseChange g).carrier,⊤)) := by
  classical
  let f := CategoryTheory.Limits.pullback.fst A.hom g
  let B := A.baseChange g
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  letI : SmoothOfRelativeDimension 1 B.hom := by
    change SmoothOfRelativeDimension 1 (CategoryTheory.Limits.pullback.snd A.hom g)
    exact MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1)
      A.hom g inferInstance
  let M := (Scheme.Modules.pullback f).obj (A.identityDivisorModule n)
  let N := B.identityDivisorModule n
  let μ := pullbackEffectiveMap f (A.identityDivisorModule n) (A.unitToIdentityDivisor n)
  let ν := B.unitToIdentityDivisor n
  let s : Γ(M,⊤) := Hom.app μ ⊤ (1 : Γ(B.carrier,⊤))
  let t : Γ(N,⊤) := Hom.app ν ⊤ (1 : Γ(B.carrier,⊤))
  choose U O hO a hy ha hI ha' hJ using A.exists_matched_identity_cartierEquation_at g
  have hframes (y : B.carrier) :
      ∃ p : Γ(M,(O y).1), ∃ q : Γ(N,(O y).1),
        IsFrameOn p (O y).1 ∧ IsFrameOn q (O y).1 ∧
        Hom.app μ (O y).1 (1 : Γ(B.carrier,(O y).1)) =
          ((f.appLE (U y).1 (O y).1 (hO y)).hom (a y)) ^ n • p ∧
        Hom.app ν (O y).1 (1 : Γ(B.carrier,(O y).1)) =
          ((f.appLE (U y).1 (O y).1 (hO y)).hom (a y)) ^ n • q := by
    exact matched_regularEquation_pullbackFrames f A.one.ker B.one.ker
      (U y) (O y) (hO y) (a y) (ha y) (hI y) (ha' y) (hJ y) n
  choose p q hp hq hs ht using hframes
  have hcover : (⨆ y : B.carrier, (O y).1) = ⊤ := by
    apply top_unique
    intro y hyTop
    exact Opens.mem_iSup.mpr ⟨y, hy y⟩
  have hinj (W : B.carrier.Opens) :
      Function.Injective (Hom.app (unitHomOfTopSection t) W) := by
    have he (a : Γ(B.carrier,W)) :
        Hom.app (unitHomOfTopSection t) W a = Hom.app ν W a := by
      rw [unitHomOfTopSection_app]
      change a • N.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op
        (Hom.app ν ⊤ (1 : Γ(B.carrier,⊤))) = _
      rw [restrict_unit_image_one]
      simpa only [smul_eq_mul, mul_one] using! (Hom.app_smul ν a (1 : Γ(B.carrier,W))).symm
    intro a b hab
    apply B.unitToIdentityDivisor_app_injective n W
    rw [← he a, ← he b]
    exact hab
  apply exists_iso_of_matched_effective_frames M N s t hinj
    (fun y => (O y).1) hcover p q hp hq
    (fun y => ((f.appLE (U y).1 (O y).1 (hO y)).hom (a y)) ^ n)
  · intro y
    exact (restrict_unit_image_one μ (O y).1).trans (hs y)
  · intro y
    exact (restrict_unit_image_one ν (O y).1).trans (ht y)

end AbelianSchemeCore
end VasiuICM
#print axioms VasiuICM.AbelianSchemeCore.exists_identityDivisor_pullback_iso

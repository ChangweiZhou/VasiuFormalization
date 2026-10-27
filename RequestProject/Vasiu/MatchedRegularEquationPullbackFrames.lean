import RequestProject.Vasiu.RegularEquationPositiveFrame
import RequestProject.Reuse.AnthropicModuleFramePullback

/-! Matched positive frames for the literal pullback map and the same transported equation.
The hypotheses are actual local regular equations; no ideal-power pullback equivalence is assumed. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry nonZeroDivisors
namespace VasiuICM
open Scheme.Modules

/-- The effective map on the pullback uses the native unit-pullback isomorphism. -/
def pullbackEffectiveMap {X Y : Scheme.{u}} (f : Y ⟶ X) (M : X.Modules)
    (μ : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ M) :
    (SheafOfModules.unit Y.ringCatSheaf : Y.Modules) ⟶ (pullback f).obj M :=
  (pullbackUnitIso f).inv ≫ (pullback f).map μ

theorem pullbackEffectiveMap_app_one {X Y : Scheme.{u}} (f : Y ⟶ X)
    (M : X.Modules) (μ : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ M)
    (U : X.Opens) (O : Y.Opens) (h : O ≤ f ⁻¹ᵁ U) :
    Hom.app (pullbackEffectiveMap f M μ) O (1 : Γ(Y, O)) =
      ((pullback f).obj M).presheaf.map (homOfLE h).op
        (pullbackLocalSection f (Hom.app μ U (1 : Γ(X, U)))) := by
  have hu : Hom.app (pullbackUnitIso f).inv (f ⁻¹ᵁ U) (1 : Γ(Y, f ⁻¹ᵁ U)) =
      pullbackLocalSection f (unitSection U) := by
    have hh := pullbackUnitIso_hom_app_pullbackLocalSection_unitSection f U
    have hi := congrArg
      (fun z => Hom.app (pullbackUnitIso f).inv (f ⁻¹ᵁ U) z) hh
    dsimp only at hi
    rw [AnthropicModuleFramePullback.iso_inv_hom_app_apply] at hi
    exact hi.symm
  have htop : Hom.app (pullbackEffectiveMap f M μ) (f ⁻¹ᵁ U)
      (1 : Γ(Y, f ⁻¹ᵁ U)) =
      pullbackLocalSection f (Hom.app μ U (1 : Γ(X, U))) := by
    change Hom.app ((pullback f).map μ) (f ⁻¹ᵁ U)
      (Hom.app (pullbackUnitIso f).inv (f ⁻¹ᵁ U) (1 : Γ(Y, f ⁻¹ᵁ U))) = _
    rw [hu]
    exact (pullbackLocalSection_app f μ (unitSection U)).symm
  have hn := AnthropicModuleFrameIsomorphism.app_map
    (pullbackEffectiveMap f M μ) h (1 : Γ(Y, f ⁻¹ᵁ U))
  have hres : (Scheme.Modules.presheaf (SheafOfModules.unit Y.ringCatSheaf : Y.Modules)).map
      (homOfLE h).op (1 : Γ(Y, f ⁻¹ᵁ U)) = (1 : Γ(Y, O)) := by
    change Y.presheaf.map (homOfLE h).op (1 : Γ(Y, f ⁻¹ᵁ U)) = (1 : Γ(Y, O))
    exact map_one _
  rw [hres, htop] at hn
  exact hn

/-- Both frames have the same coefficient, the literal image of the supplied parameter. -/
theorem matched_regularEquation_pullbackFrames {X Y : Scheme.{u}} (f : Y ⟶ X)
    (I : X.IdealSheafData) (J : Y.IdealSheafData)
    (U : X.affineOpens) (O : Y.affineOpens) (h : O.1 ≤ f ⁻¹ᵁ U.1)
    (t : Γ(X, U.1)) (ht : t ∈ nonZeroDivisors Γ(X, U.1))
    (hI : I.ideal U = Ideal.span {t})
    (ht' : (f.appLE U.1 O.1 h).hom t ∈ nonZeroDivisors Γ(Y, O.1))
    (hJ : J.ideal O = Ideal.span {(f.appLE U.1 O.1 h).hom t}) (n : ℕ) :
    ∃ p : Γ((pullback f).obj (dual ((I ^ n).toModules)), O.1),
      ∃ q : Γ(dual ((J ^ n).toModules), O.1),
        IsFrameOn p O.1 ∧ IsFrameOn q O.1 ∧
        Hom.app (pullbackEffectiveMap f (dual ((I ^ n).toModules))
          (I ^ n).unitToDualModules) O.1 (1 : Γ(Y, O.1)) =
            ((f.appLE U.1 O.1 h).hom t) ^ n • p ∧
        Hom.app (J ^ n).unitToDualModules O.1 (1 : Γ(Y, O.1)) =
            ((f.appLE U.1 O.1 h).hom t) ^ n • q := by
  obtain ⟨η, hη, hηeq⟩ := regularEquation_positiveFrame I U t ht hI n
  obtain ⟨q, hq, hqeq⟩ := regularEquation_positiveFrame J O
    ((f.appLE U.1 O.1 h).hom t) ht' hJ n
  let P := (pullback f).obj (dual ((I ^ n).toModules))
  let p : Γ(P, O.1) := P.presheaf.map (homOfLE h).op (pullbackLocalSection f η)
  have hp : IsFrameOn p O.1 := ((hη.pullbackLocalSection f).map (homOfLE h)).mono h
  refine ⟨p, q, hp, hq, ?_, hqeq⟩
  rw [pullbackEffectiveMap_app_one f _ _ U.1 O.1 h, hηeq,
    pullbackLocalSection_smul, Scheme.Modules.map_smul]
  change Y.presheaf.map (homOfLE h).op ((f.app U.1).hom (t ^ n)) • p = _
  have he : Y.presheaf.map (homOfLE h).op ((f.app U.1).hom (t ^ n)) =
      ((f.appLE U.1 O.1 h).hom t) ^ n := by
    change (f.appLE U.1 O.1 h).hom (t ^ n) = _
    exact map_pow _ _ _
  rw [he]

end VasiuICM
#print axioms VasiuICM.pullbackEffectiveMap_app_one
#print axioms VasiuICM.matched_regularEquation_pullbackFrames

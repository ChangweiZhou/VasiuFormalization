import RequestProject.Vasiu.DonorAffineLocalizing
import RequestProject.Reuse.AnthropicModuleFramePullback

/-! Native pullback sections along an open
immersion identify with literal original sections on image(top). The scalar
transport is stated explicitly through j.appIso; no base-linearity is assumed.
The actual global pullback section becomes the actual restriction map. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
open Scheme.Modules
variable {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (M : X.Modules)

/-- Native pullback-top sections as literal sections on the open image. -/
def openImmersionPullbackTopEquiv :
    Γ((Scheme.Modules.pullback j).obj M,⊤) ≃+ Γ(M,j ''ᵁ (⊤ : Y.Opens)) where
  toFun s := (M.restrictAppIso j ⊤).hom
    (Hom.app ((restrictFunctorIsoPullback j).app M).inv ⊤ s)
  invFun s := Hom.app ((restrictFunctorIsoPullback j).app M).hom ⊤
    ((M.restrictAppIso j ⊤).inv s)
  left_inv s := by
    dsimp only
    rw [Iso.hom_inv_id_apply]
    exact AnthropicModuleFramePullback.iso_inv_hom_app_apply
      ((restrictFunctorIsoPullback j).app M).symm ⊤ s
  right_inv s := by
    dsimp only
    rw [AnthropicModuleFramePullback.iso_inv_hom_app_apply]
    exact Iso.inv_hom_id_apply (M.restrictAppIso j ⊤) s
  map_add' s t := by simp only [map_add]

/-- Exact scalar transport: source scalars pass through the actual open appIso inverse. -/
theorem openImmersionPullbackTopEquiv_smul
    (r : Γ(Y,⊤)) (s : Γ((Scheme.Modules.pullback j).obj M,⊤)) :
    openImmersionPullbackTopEquiv j M (r • s) =
      (j.appIso ⊤).inv r • openImmersionPullbackTopEquiv j M s := by
  change (M.restrictAppIso j ⊤).hom
      (Hom.app ((restrictFunctorIsoPullback j).app M).inv ⊤ (r • s)) = _
  rw [Hom.app_smul, smul_restrictAppIso_hom_apply]
  rfl

/-- The canonical pullback of an original global section is literal restriction. -/
theorem openImmersionPullbackTopEquiv_pullbackLocalSection (s : Γ(M,⊤)) :
    openImmersionPullbackTopEquiv j M (pullbackLocalSection j s) =
      M.presheaf.map (homOfLE (show j ''ᵁ (⊤ : Y.Opens) ≤ ⊤ from le_top)).op s := by
  change (M.restrictAppIso j ⊤).hom
      (Hom.app ((restrictFunctorIsoPullback j).app M).inv ⊤
        (pullbackLocalSection j s)) = _
  rw [AnthropicModuleFramePullback.pullbackLocalSection_openImmersion]
  change (M.restrictAppIso j ⊤).hom
    (Hom.app ((restrictFunctorIsoPullback j).app M).inv ⊤
      (Hom.app ((restrictFunctorIsoPullback j).app M).hom ⊤
        (Hom.app ((restrictAdjunction j).unit.app M) ⊤ s))) = _
  rw [AnthropicModuleFramePullback.iso_inv_hom_app_apply]
  rw [restrictAdjunction_unit_app_app]
  rfl

end VasiuICM
#print axioms VasiuICM.openImmersionPullbackTopEquiv
#print axioms VasiuICM.openImmersionPullbackTopEquiv_smul
#print axioms VasiuICM.openImmersionPullbackTopEquiv_pullbackLocalSection
